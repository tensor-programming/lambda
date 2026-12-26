//! 3-way differential tests comparing:
//! 1. Real WebAssembly execution in V8 (via `node`),
//! 2. Exact pure-Rust IR evaluation (`lambda::eval`), and
//! 3. Generated Rocq/Coq definitions evaluated via `coqc` (`vm_compute`).

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use lambda::emit::rocq::ROCQ_PRELUDE;
use lambda::eval::{EvalError, EvalTrap, Value, eval_pure, eval_with_effects};
use lambda::{
    EffectEncoding, RocqOptions, apply_contracts, emit_rocq, emit_rocq_with_options, lift_wat,
};

const BANK_WAT: &str = include_str!("../examples/bank.wat");
const BV_OPS_WAT: &str = include_str!("../examples/bv_ops.wat");
const TRAPS_AND_CONV_WAT: &str = include_str!("../examples/traps_and_conv.wat");
const CONTROL_FLOW_WAT: &str = include_str!("../examples/control_flow.wat");
const LOOPS_WAT: &str = include_str!("../examples/loops.wat");
const PHASE3_TYPES_WAT: &str = include_str!("../examples/phase3_types.wat");
const STATEFUL_BANK_WAT: &str = include_str!("../examples/stateful_bank.wat");
const STATEFUL_BANK_CONTRACTS: &str = include_str!("../examples/stateful_bank.contracts");

static TEMP_ID: AtomicUsize = AtomicUsize::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Self {
        let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = PathBuf::from("target").join(format!("{prefix}_{pid}_{id}"));
        // Best-effort cleanup of any stale temp directory before creating a fresh one.
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self(path)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        // Best-effort cleanup; ignore if already absent or temporarily locked on Windows.
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Outcome {
    I32(i32),
    I64(i64),
    Trap(EvalTrap),
}

impl From<Result<Value, EvalError>> for Outcome {
    fn from(res: Result<Value, EvalError>) -> Self {
        match res {
            Ok(Value::I32(v)) => Self::I32(v),
            Ok(Value::I64(v)) => Self::I64(v),
            Err(EvalError::Trap(t)) => Self::Trap(t),
            other => panic!("unexpected eval outcome: {other:?}"),
        }
    }
}

fn format_z(v: i64) -> String {
    if v < 0 {
        format!("({v})")
    } else {
        v.to_string()
    }
}

fn coq_expect_pure_i32(call: &str, expected: Outcome) -> String {
    match expected {
        Outcome::I32(v) => format!("Z.eqb (bv_unsigned ({call})) (bv_unsigned (i32_of_Z {}))", format_z(i64::from(v))),
        other => panic!("expected pure i32 outcome, got {other:?}"),
    }
}

fn coq_expect_pure_i64(call: &str, expected: Outcome) -> String {
    match expected {
        Outcome::I64(v) => format!("Z.eqb (bv_unsigned ({call})) (bv_unsigned (i64_of_Z {}))", format_z(v)),
        other => panic!("expected pure i64 outcome, got {other:?}"),
    }
}

fn coq_expect_res_i32(call: &str, expected: Outcome) -> String {
    match expected {
        Outcome::I32(v) => format!(
            "match {call} with Ok r => Z.eqb (bv_unsigned r) (bv_unsigned (i32_of_Z {})) | Err _ => false end",
            format_z(i64::from(v))
        ),
        Outcome::Trap(EvalTrap::DivByZero) => {
            format!("match {call} with Err TrapDivByZero => true | _ => false end")
        }
        Outcome::Trap(EvalTrap::IntOverflow) => {
            format!("match {call} with Err TrapIntOverflow => true | _ => false end")
        }
        Outcome::Trap(EvalTrap::Unreachable) => {
            format!("match {call} with Err TrapUnreachable => true | _ => false end")
        }
        Outcome::Trap(EvalTrap::OutOfFuel) => {
            format!("match {call} with Err TrapOutOfFuel => true | _ => false end")
        }
        Outcome::Trap(EvalTrap::OutOfBounds) => {
            format!("match {call} with Err TrapOutOfBounds => true | _ => false end")
        }
        Outcome::Trap(EvalTrap::NullRef) => {
            format!("match {call} with Err TrapNullRef => true | _ => false end")
        }
        Outcome::Trap(EvalTrap::CastFailure) => {
            format!("match {call} with Err TrapCastFailure => true | _ => false end")
        }
        Outcome::Trap(other) => panic!("unhandled trap variant in differential check: {other}"),
        Outcome::I64(_) => panic!("unexpected i64 for res i32"),
    }
}

struct XorShift64(u64);

impl XorShift64 {
    fn next_i32(&mut self) -> i32 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x as i32
    }
}

const EDGE_I32: &[i32] = &[
    0,
    1,
    -1,
    2,
    3,
    -2,
    127,
    128,
    255,
    -128,
    32767,
    32768,
    i32::MIN,
    i32::MAX,
];

const BANK_IMPORTS: &str = r#"{
  db: {
    load_account: (id) => {
      if (id === 1n) return mkAccount(500n, 1);
      if (id === 2n) return mkAccount(500n, 0);
      if (id === 3n) return mkAccount(0n, 1);
      return mkAccount(-10n, 1);
    },
    save_balance: (_id, _bal) => 1
  }
}"#;

/// Runs a batch of calls against a compiled `.wasm` file in Node/V8.
/// Each call entry is `(func_name, args)`; imports are a JavaScript expression.
fn run_node_batch(
    dir: &TempDir,
    wat_src: &str,
    calls: &[(&str, Vec<Value>)],
    imports: &str,
) -> Vec<Outcome> {
    let wasm_bytes = wat::parse_str(wat_src).expect("parse wat for v8");
    let wasm_path = dir.0.join("mod.wasm");
    fs::write(&wasm_path, wasm_bytes).expect("write mod.wasm");

    let mut js_calls = String::from("[");
    for (i, (func, args)) in calls.iter().enumerate() {
        if i > 0 {
            js_calls.push(',');
        }
        let _ = write!(js_calls, r#"{{"fn":"{func}","args":["#);
        for (j, arg) in args.iter().enumerate() {
            if j > 0 {
                js_calls.push(',');
            }
            match arg {
                Value::I32(v) => {
                    let _ = write!(js_calls, r#"{{"t":"i32","v":{v}}}"#);
                }
                Value::I64(v) => {
                    let _ = write!(js_calls, r#"{{"t":"i64","v":"{v}"}}"#);
                }
                Value::Struct { name, fields } if name == "Account" => {
                    let Value::I64(bal) = fields[0].1 else {
                        panic!("expected i64 balance");
                    };
                    let Value::I32(act) = fields[1].1 else {
                        panic!("expected i32 active");
                    };
                    let _ = write!(js_calls, r#"{{"t":"acct","bal":"{bal}","act":{act}}}"#);
                }
                other => panic!("unsupported arg in node harness: {other:?}"),
            }
        }
        js_calls.push_str("]}");
    }
    js_calls.push(']');

    let script = format!(
        r#"
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(bytes);
let mkAccount = null;
const imports = {imports};
const inst = new WebAssembly.Instance(mod, imports);
if (inst.exports.__mk_account) mkAccount = inst.exports.__mk_account;
const calls = {js_calls};
const out = calls.map(c => {{
  const args = c.args.map(a => {{
    if (a.t === 'i32') return a.v | 0;
    if (a.t === 'i64') return BigInt(a.v);
    if (a.t === 'acct') return mkAccount(BigInt(a.bal), a.act | 0);
  }});
  try {{
    const r = inst.exports[c.fn](...args);
    if (typeof r === 'bigint') return {{ ok: 'i64', v: r.toString() }};
    return {{ ok: 'i32', v: r | 0 }};
  }} catch (e) {{
    const msg = String(e && e.message || e).toLowerCase();
    if (msg.includes('divide by zero') || msg.includes('remainder by zero')) return {{ trap: 'div_by_zero' }};
    if (msg.includes('unrepresentable') || msg.includes('overflow')) return {{ trap: 'int_overflow' }};
    if (msg.includes('out of bounds')) return {{ trap: 'out_of_bounds' }};
    if (msg.includes('null')) return {{ trap: 'null_ref' }};
    if (msg.includes('illegal cast') || msg.includes('cast failure')) return {{ trap: 'cast_failure' }};
    if (msg.includes('unreachable')) return {{ trap: 'unreachable' }};
    throw e;
  }}
}});
process.stdout.write(JSON.stringify(out));
"#,
    );

    let script_path = dir.0.join("run.js");
    fs::write(&script_path, script).expect("write run.js");

    let output = Command::new("node")
        .arg(&script_path)
        .arg(&wasm_path)
        .output()
        .expect("run node");
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    parse_node_outcomes(&stdout)
}

fn parse_node_outcomes(json: &str) -> Vec<Outcome> {
    let trimmed = json.trim();
    assert!(trimmed.starts_with('[') && trimmed.ends_with(']'));
    let inner = &trimmed[1..trimmed.len() - 1];
    if inner.is_empty() {
        return Vec::new();
    }
    let mut results = Vec::new();
    for item in inner.split("},{") {
        let obj = item.trim_start_matches('{').trim_end_matches('}');
        if obj.contains(r#""trap":"div_by_zero""#) {
            results.push(Outcome::Trap(EvalTrap::DivByZero));
        } else if obj.contains(r#""trap":"int_overflow""#) {
            results.push(Outcome::Trap(EvalTrap::IntOverflow));
        } else if obj.contains(r#""trap":"out_of_bounds""#) {
            results.push(Outcome::Trap(EvalTrap::OutOfBounds));
        } else if obj.contains(r#""trap":"null_ref""#) {
            results.push(Outcome::Trap(EvalTrap::NullRef));
        } else if obj.contains(r#""trap":"cast_failure""#) {
            results.push(Outcome::Trap(EvalTrap::CastFailure));
        } else if obj.contains(r#""trap":"unreachable""#) {
            results.push(Outcome::Trap(EvalTrap::Unreachable));
        } else if obj.contains(r#""ok":"i32""#) {
            let v_str = obj
                .split(r#""v":"#)
                .nth(1)
                .expect("i32 v field")
                .trim();
            results.push(Outcome::I32(v_str.parse::<i32>().expect("parse i32")));
        } else if obj.contains(r#""ok":"i64""#) {
            let v_str = obj
                .split(r#""v":""#)
                .nth(1)
                .expect("i64 v field")
                .trim_end_matches('"');
            results.push(Outcome::I64(v_str.parse::<i64>().expect("parse i64")));
        } else {
            panic!("unrecognized node outcome: {obj}");
        }
    }
    results
}

fn run_coq_checks(dir: &TempDir, mod_name: &str, generated_v: &str, checks: &[String]) {
    let prelude_path = dir.0.join("WasmBV.v");
    let mod_path = dir.0.join(format!("{mod_name}.v"));
    let check_path = dir.0.join("diff_checks.v");

    fs::write(&prelude_path, ROCQ_PRELUDE).expect("write WasmBV.v");
    fs::write(&mod_path, generated_v).expect("write generated .v");

    let mut script = String::new();
    let _ = writeln!(script, "From Coq Require Import ZArith Bool.");
    let _ = writeln!(script, "Require Import WasmBV {mod_name}.");
    let _ = writeln!(script, "Open Scope Z_scope.");
    if mod_name == "bank" {
        let _ = writeln!(
            script,
            "Definition mock_eff : Effects := mk_Effects\n\
             (fun id => if Z.eqb (bv_unsigned id) 1 then mk_Account (i64_of_Z 500) (i32_of_Z 1)\n\
                        else if Z.eqb (bv_unsigned id) 2 then mk_Account (i64_of_Z 500) (i32_of_Z 0)\n\
                        else if Z.eqb (bv_unsigned id) 3 then mk_Account (i64_of_Z 0) (i32_of_Z 1)\n\
                        else mk_Account (i64_of_Z (-10)) (i32_of_Z 1))\n\
             (fun _ _ => i32_of_Z 1)."
        );
    }
    if mod_name == "stateful_bank" {
        let _ = writeln!(
            script,
            "Definition ledger_eff : Effects Account :=\n\
             mk_Effects (fun _ s => (s, s)) (fun _ nb s => (i32_of_Z 1, mk_Account nb (active s)))."
        );
    }
    for (idx, expr) in checks.iter().enumerate() {
        let _ = writeln!(script, "Example diff_check_{idx} : ({expr}) = true.");
        let _ = writeln!(script, "Proof. vm_compute; reflexivity. Qed.");
    }
    fs::write(&check_path, script).expect("write diff_checks.v");

    for file in [&prelude_path, &mod_path, &check_path] {
        let status = Command::new("coqc")
            .arg("-Q")
            .arg(&dir.0)
            .arg("")
            .arg(file)
            .status()
            .expect("run coqc");
        assert!(
            status.success(),
            "coqc failed on {}",
            file.display()
        );
    }
}

#[test]
fn differential_bv_ops_v8_ir_and_rocq() {
    let dir = TempDir::new("diff_bv_ops");
    let module = lift_wat(BV_OPS_WAT).unwrap();
    let mut rng = XorShift64(0xDEAD_BEEF_CAFE_BABE);

    let mut pairs: Vec<(i32, i32)> = vec![
        (0, 0),
        (i32::MAX, 1),
        (i32::MIN, -1),
        (-1, 1),
        (0, -1),
        (-1, 0),
        (-1, 31),
        (-1, 33),
        (123456, 7),
    ];
    for _ in 0..32 {
        pairs.push((rng.next_i32(), rng.next_i32()));
    }

    let mut calls = Vec::new();
    for &(a, b) in &pairs {
        for f in ["wrap_add_i32", "is_lt_unsigned", "arith_shr", "logic_shr"] {
            calls.push((f, vec![Value::I32(a), Value::I32(b)]));
        }
    }

    let v8_out = run_node_batch(&dir, BV_OPS_WAT, &calls, "{}");
    let mut coq_checks = Vec::new();

    for (i, ((func, args), v8)) in calls.iter().zip(&v8_out).enumerate() {
        let ir = Outcome::from(eval_pure(&module, func, args));
        assert_eq!(&ir, v8, "mismatch on {func}({args:?})");
        if i < 36 {
            let (Value::I32(a), Value::I32(b)) = (&args[0], &args[1]) else {
                unreachable!()
            };
            let call = format!(
                "{func} (i32_of_Z {}) (i32_of_Z {})",
                format_z(i64::from(*a)),
                format_z(i64::from(*b))
            );
            coq_checks.push(coq_expect_pure_i32(&call, ir));
        }
    }

    run_coq_checks(&dir, "bv_ops", &emit_rocq(&module), &coq_checks);
}

#[test]
fn differential_traps_and_conv_v8_ir_and_rocq() {
    let dir = TempDir::new("diff_traps");
    let module = lift_wat(TRAPS_AND_CONV_WAT).unwrap();
    let mut rng = XorShift64(0x1234_5678_9ABC_DEF0);

    let mut pairs: Vec<(i32, i32)> = vec![
        (10, 0),
        (0, 0),
        (i32::MIN, -1),
        (i32::MIN, 1),
        (i32::MAX, -1),
        (-7, 3),
        (7, -3),
        (-7, -3),
        (6, 2),
        (1, 31),
        (0xff, 8),
        (i32::MIN, 1),
    ];
    for _ in 0..16 {
        pairs.push((rng.next_i32(), rng.next_i32()));
    }

    let mut calls = Vec::new();
    for &(a, b) in &pairs {
        for f in [
            "safe_div_u",
            "checked_div_s",
            "checked_rem_s",
            "div_plus_one",
            "rotl_i32",
            "rotr_i32",
        ] {
            calls.push((f, vec![Value::I32(a), Value::I32(b)]));
        }
    }
    for &x in EDGE_I32 {
        for f in [
            "require_nonneg",
            "clz_i32",
            "ctz_i32",
            "popcnt_i32",
            "roundtrip_s",
            "roundtrip_u",
            "sign_ext8",
        ] {
            calls.push((f, vec![Value::I32(x)]));
        }
    }

    let v8_out = run_node_batch(&dir, TRAPS_AND_CONV_WAT, &calls, "{}");
    let mut coq_checks = Vec::new();

    for (i, ((func, args), v8)) in calls.iter().zip(&v8_out).enumerate() {
        let ir = Outcome::from(eval_pure(&module, func, args));
        assert_eq!(&ir, v8, "mismatch on {func}({args:?})");

        let is_trapping = module
            .functions
            .iter()
            .find(|f| f.name == *func)
            .unwrap()
            .can_trap;
        // Check all edge pairs (first 12 * 6 = 72? keep ~40 crisp Coq checks) plus all unary edge cases.
        if i < 30 || matches!(args.len(), 1) {
            let arg_str: Vec<String> = args
                .iter()
                .map(|a| match a {
                    Value::I32(n) => format!("(i32_of_Z {})", format_z(i64::from(*n))),
                    _ => unreachable!(),
                })
                .collect();
            let call = format!("{func} {}", arg_str.join(" "));
            coq_checks.push(if is_trapping {
                coq_expect_res_i32(&call, ir)
            } else {
                coq_expect_pure_i32(&call, ir)
            });
        }
    }

    run_coq_checks(&dir, "traps_and_conv", &emit_rocq(&module), &coq_checks);
}

#[test]
fn differential_control_flow_v8_ir_and_rocq() {
    let dir = TempDir::new("diff_cf");
    let module = lift_wat(CONTROL_FLOW_WAT).unwrap();
    let mut rng = XorShift64(0xCAFE_0123_4567_89AB);

    let mut xs: Vec<i32> = EDGE_I32.to_vec();
    for _ in 0..20 {
        xs.push(rng.next_i32());
    }

    let mut calls = Vec::new();
    for &x in &xs {
        for f in ["guard_return", "classify", "abs_plus_one", "branch_mut_local"] {
            calls.push((f, vec![Value::I32(x)]));
        }
    }
    for &(a, b) in &[
        (0, 5),
        (5, 7),
        (-3, 3),
        (10, 0),
        (i32::MAX, 1),
        (i32::MIN, -1),
        (42, 6),
    ] {
        calls.push(("early_exit", vec![Value::I32(a), Value::I32(b)]));
        calls.push(("safe_div_early_return", vec![Value::I32(a), Value::I32(b)]));
    }

    let v8_out = run_node_batch(&dir, CONTROL_FLOW_WAT, &calls, "{}");
    let mut coq_checks = Vec::new();

    for (i, ((func, args), v8)) in calls.iter().zip(&v8_out).enumerate() {
        let ir = Outcome::from(eval_pure(&module, func, args));
        assert_eq!(&ir, v8, "mismatch on {func}({args:?})");

        let is_trapping = module
            .functions
            .iter()
            .find(|f| f.name == *func)
            .unwrap()
            .can_trap;
        if i < 24 || args.len() == 2 {
            let arg_str: Vec<String> = args
                .iter()
                .map(|a| match a {
                    Value::I32(n) => format!("(i32_of_Z {})", format_z(i64::from(*n))),
                    _ => unreachable!(),
                })
                .collect();
            let call = format!("{func} {}", arg_str.join(" "));
            coq_checks.push(if is_trapping {
                coq_expect_res_i32(&call, ir)
            } else {
                coq_expect_pure_i32(&call, ir)
            });
        }
    }

    run_coq_checks(&dir, "control_flow", &emit_rocq(&module), &coq_checks);
}

#[test]
fn differential_bank_wasmgc_and_effects_v8_ir_and_rocq() {
    let dir = TempDir::new("diff_bank");
    let module = lift_wat(BANK_WAT).unwrap();

    // Add a tiny test-only constructor export so V8 JS can instantiate WasmGC $Account values.
    let bank_with_ctor = BANK_WAT.trim_end().strip_suffix(')').expect("closing paren").to_string()
        + "\n  (func (export \"__mk_account\") (param i64 i32) (result (ref $Account))\n\
           (struct.new $Account (local.get 0) (local.get 1))))\n";

    let mut calls = Vec::new();
    for &(bal, act, amt) in &[
        (500i64, 1i32, 100i64),
        (500, 1, 500),
        (500, 1, 501),
        (500, 1, 0),
        (500, 1, -10),
        (500, 0, 100),
        (0, 1, 1),
        (i64::MAX, 1, i64::MAX),
        (-10, 1, 5),
    ] {
        let acct = Value::Struct {
            name: "Account".to_string(),
            fields: vec![
                ("balance".to_string(), Value::I64(bal)),
                ("active".to_string(), Value::I32(act)),
            ],
        };
        calls.push(("can_withdraw", vec![acct, Value::I64(amt)]));
    }

    for &(id, amt) in &[
        (1i64, 120i64),
        (1, 500),
        (1, 501),
        (1, 0),
        (1, -5),
        (2, 10),
        (3, 1),
        (99, 1),
    ] {
        calls.push(("withdraw", vec![Value::I64(id), Value::I64(amt)]));
    }

    let v8_out = run_node_batch(&dir, &bank_with_ctor, &calls, BANK_IMPORTS);
    let mut mock_eff = |eff: &str, args: &[Value]| -> Result<Value, EvalError> {
        match eff {
            "load_account" => {
                let Value::I64(id) = args[0] else {
                    panic!("expected i64 id");
                };
                let (bal, act) = match id {
                    1 => (500, 1),
                    2 => (500, 0),
                    3 => (0, 1),
                    _ => (-10, 1),
                };
                Ok(Value::Struct {
                    name: "Account".to_string(),
                    fields: vec![
                        ("balance".to_string(), Value::I64(bal)),
                        ("active".to_string(), Value::I32(act)),
                    ],
                })
            }
            "save_balance" => Ok(Value::I32(1)),
            other => Err(EvalError::UnhandledEffect(other.to_string())),
        }
    };

    let mut coq_checks = Vec::new();
    for ((func, args), v8) in calls.iter().zip(&v8_out) {
        let ir = Outcome::from(eval_with_effects(&module, func, args, &mut mock_eff));
        assert_eq!(&ir, v8, "mismatch on {func}({args:?})");

        if *func == "can_withdraw" {
            let Value::Struct { fields, .. } = &args[0] else {
                unreachable!()
            };
            let Value::I64(bal) = fields[0].1 else {
                unreachable!()
            };
            let Value::I32(act) = fields[1].1 else {
                unreachable!()
            };
            let Value::I64(amt) = args[1] else {
                unreachable!()
            };
            let call = format!(
                "can_withdraw (mk_Account (i64_of_Z {}) (i32_of_Z {})) (i64_of_Z {})",
                format_z(bal),
                format_z(i64::from(act)),
                format_z(amt)
            );
            coq_checks.push(coq_expect_pure_i32(&call, ir));
        } else {
            let (Value::I64(id), Value::I64(amt)) = (&args[0], &args[1]) else {
                unreachable!()
            };
            let call = format!(
                "withdraw mock_eff (i64_of_Z {}) (i64_of_Z {})",
                format_z(*id),
                format_z(*amt)
            );
            coq_checks.push(coq_expect_pure_i64(&call, ir));
        }
    }

    run_coq_checks(&dir, "bank", &emit_rocq(&module), &coq_checks);
}

#[test]
fn differential_loops_and_recursion_v8_ir_and_rocq() {
    use lambda::eval::eval_pure_with_fuel;

    let dir = TempDir::new("diff_loops");
    let module = lift_wat(LOOPS_WAT).unwrap();
    let fuel: usize = 60;

    let calls: Vec<(&str, Vec<Value>)> = vec![
        ("sum_to_n", vec![Value::I32(-1)]),
        ("sum_to_n", vec![Value::I32(0)]),
        ("sum_to_n", vec![Value::I32(5)]),
        ("sum_to_n", vec![Value::I32(10)]),
        ("first_ge_ten", vec![Value::I32(1)]),
        ("first_ge_ten", vec![Value::I32(7)]),
        ("first_ge_ten", vec![Value::I32(10)]),
        ("first_ge_ten", vec![Value::I32(15)]),
        ("nested_mul", vec![Value::I32(0), Value::I32(4)]),
        ("nested_mul", vec![Value::I32(3), Value::I32(4)]),
        ("nested_mul", vec![Value::I32(5), Value::I32(3)]),
        ("fact", vec![Value::I32(0)]),
        ("fact", vec![Value::I32(1)]),
        ("fact", vec![Value::I32(5)]),
        ("fact", vec![Value::I32(12)]),
        ("fact", vec![Value::I32(13)]), // wraps i32!
        ("fact_plus_one", vec![Value::I32(5)]),
        ("is_even", vec![Value::I32(0)]),
        ("is_even", vec![Value::I32(6)]),
        ("is_even", vec![Value::I32(7)]),
        ("is_odd", vec![Value::I32(0)]),
        ("is_odd", vec![Value::I32(6)]),
        ("is_odd", vec![Value::I32(7)]),
    ];

    let v8_out = run_node_batch(&dir, LOOPS_WAT, &calls, "{}");
    let mut coq_checks = Vec::new();

    for ((func, args), v8) in calls.iter().zip(&v8_out) {
        let ir = Outcome::from(eval_pure_with_fuel(&module, func, args, fuel));
        assert_eq!(&ir, v8, "mismatch on {func}({args:?})");

        let arg_str: Vec<String> = args
            .iter()
            .map(|a| match a {
                Value::I32(n) => format!("(i32_of_Z {})", format_z(i64::from(*n))),
                _ => unreachable!(),
            })
            .collect();
        let call = format!("{func} {fuel}%nat {}", arg_str.join(" "));
        coq_checks.push(coq_expect_res_i32(&call, ir));
    }

    // Also verify out-of-fuel matches between Rust IR evaluator and Rocq vm_compute.
    let oof = Outcome::from(eval_pure_with_fuel(
        &module,
        "sum_to_n",
        &[Value::I32(10)],
        3,
    ));
    assert_eq!(oof, Outcome::Trap(EvalTrap::OutOfFuel));
    coq_checks.push(coq_expect_res_i32(
        "sum_to_n 3%nat (i32_of_Z 10)",
        oof,
    ));

    run_coq_checks(&dir, "loops", &emit_rocq(&module), &coq_checks);
}

#[test]
fn differential_phase3_types_v8_ir_and_rocq() {
    use lambda::eval::eval_pure_with_fuel;

    let dir = TempDir::new("diff_phase3");
    let module = lift_wat(PHASE3_TYPES_WAT).unwrap();
    let fuel: usize = 30;

    let calls: Vec<(&str, Vec<Value>)> = vec![
        ("make_arr_len", vec![Value::I32(42), Value::I32(0)]),
        ("make_arr_len", vec![Value::I32(42), Value::I32(5)]),
        (
            "fixed_arr_get",
            vec![Value::I32(10), Value::I32(20), Value::I32(30), Value::I32(0)],
        ),
        (
            "fixed_arr_get",
            vec![Value::I32(10), Value::I32(20), Value::I32(30), Value::I32(2)],
        ),
        (
            "fixed_arr_get",
            vec![Value::I32(10), Value::I32(20), Value::I32(30), Value::I32(3)],
        ),
        (
            "fixed_arr_get",
            vec![Value::I32(10), Value::I32(20), Value::I32(30), Value::I32(-1)],
        ),
        ("sum_array", vec![Value::I32(7), Value::I32(0)]),
        ("sum_array", vec![Value::I32(7), Value::I32(4)]),
        ("sum_array", vec![Value::I32(-3), Value::I32(5)]),
        ("make_two_list_sum", vec![Value::I32(11), Value::I32(31)]),
        ("make_two_list_sum", vec![Value::I32(i32::MAX), Value::I32(1)]),
        ("test_circle_score", vec![Value::I32(9)]),
        ("test_rect_score", vec![Value::I32(6), Value::I32(7)]),
        ("test_cast_rect_as_circle", vec![Value::I32(3), Value::I32(4)]),
        ("test_is_circle_on_circle", vec![Value::I32(5)]),
        ("test_is_circle_on_rect", vec![Value::I32(3), Value::I32(4)]),
        (
            "keyword_collision",
            vec![Value::I32(1), Value::I32(2), Value::I32(4), Value::I32(8)],
        ),
    ];

    let v8_out = run_node_batch(&dir, PHASE3_TYPES_WAT, &calls, "{}");
    let mut coq_checks = Vec::new();

    for ((func, args), v8) in calls.iter().zip(&v8_out) {
        let ir = Outcome::from(eval_pure_with_fuel(&module, func, args, fuel));
        assert_eq!(&ir, v8, "mismatch on {func}({args:?})");

        let meta = module.functions.iter().find(|f| f.name == *func).unwrap();
        let arg_str: Vec<String> = args
            .iter()
            .map(|a| match a {
                Value::I32(n) => format!("(i32_of_Z {})", format_z(i64::from(*n))),
                _ => unreachable!(),
            })
            .collect();
        let call = if meta.uses_fuel {
            format!("{func} {fuel}%nat {}", arg_str.join(" "))
        } else {
            format!("{func} {}", arg_str.join(" "))
        };
        coq_checks.push(if meta.can_trap {
            coq_expect_res_i32(&call, ir)
        } else {
            coq_expect_pure_i32(&call, ir)
        });
    }

    run_coq_checks(&dir, "phase3_types", &emit_rocq(&module), &coq_checks);
}

#[test]
fn differential_stateful_bank_v8_ir_and_rocq() {
    let dir = TempDir::new("diff_stateful_bank");
    let mut module = lift_wat(STATEFUL_BANK_WAT).unwrap();
    apply_contracts(&mut module, STATEFUL_BANK_CONTRACTS).unwrap();

    // Test-only helper to instantiate WasmGC $Account inside Node/V8.
    let wat_with_ctor = STATEFUL_BANK_WAT
        .trim_end()
        .strip_suffix(')')
        .expect("closing paren")
        .to_string()
        + "\n  (func (export \"__mk_account\") (param i64 i32) (result (ref $Account))\n\
           (struct.new $Account (local.get 0) (local.get 1))))\n";

    // Each scenario: (func, init_bal, init_active, args)
    let scenarios: Vec<(&str, i64, i32, Vec<i64>)> = vec![
        ("double_withdraw", 500, 1, vec![1, 200, 250]),
        ("double_withdraw", 500, 1, vec![1, 300, 300]),
        ("double_withdraw", 500, 0, vec![1, 100, 50]),
        ("withdraw_once", 500, 1, vec![1, 0]),
        ("withdraw_once", 500, 1, vec![1, 500]),
        ("withdraw_split", 500, 1, vec![1, 300, 3]),
        ("withdraw_split", 500, 1, vec![1, 300, 0]),
    ];

    let wasm_bytes = wat::parse_str(&wat_with_ctor).expect("parse stateful_bank wat");
    let wasm_path = dir.0.join("stateful.wasm");
    fs::write(&wasm_path, wasm_bytes).expect("write stateful.wasm");

    let mut js_scenarios = String::from("[");
    for (i, (func, bal, act, args)) in scenarios.iter().enumerate() {
        if i > 0 {
            js_scenarios.push(',');
        }
        let arg_strs: Vec<String> = args.iter().map(|a| format!(r#""{a}""#)).collect();
        let _ = write!(
            js_scenarios,
            r#"{{"fn":"{func}","bal":"{bal}","act":{act},"args":[{}]}}"#,
            arg_strs.join(",")
        );
    }
    js_scenarios.push(']');

    let script = format!(
        r#"
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[2]);
const mod = new WebAssembly.Module(bytes);
const scenarios = {js_scenarios};
const out = scenarios.map(sc => {{
  let curBal = BigInt(sc.bal);
  const curAct = sc.act | 0;
  let mkAccount = null;
  const inst = new WebAssembly.Instance(mod, {{
    db: {{
      load_account: (_id) => mkAccount(curBal, curAct),
      save_balance: (_id, nb) => {{ curBal = nb; return 1; }}
    }}
  }});
  mkAccount = inst.exports.__mk_account;
  const args = sc.args.map(a => BigInt(a));
  try {{
    const r = inst.exports[sc.fn](...args);
    return {{ ok: r.toString(), bal: curBal.toString() }};
  }} catch (e) {{
    const msg = String(e && e.message || e).toLowerCase();
    if (msg.includes('divide by zero')) return {{ trap: 'div_by_zero', bal: curBal.toString() }};
    throw e;
  }}
}});
process.stdout.write(JSON.stringify(out));
"#
    );
    let script_path = dir.0.join("run_stateful.js");
    fs::write(&script_path, script).expect("write run_stateful.js");

    let output = Command::new("node")
        .arg(&script_path)
        .arg(&wasm_path)
        .output()
        .expect("run node stateful");
    assert!(
        output.status.success(),
        "node failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let stdout = String::from_utf8(output.stdout).expect("utf8");
    let items: Vec<&str> = stdout
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']')
        .split("},{")
        .collect();
    assert_eq!(items.len(), scenarios.len());

    let mut coq_checks = Vec::new();
    for ((func, init_bal, init_act, args), raw_v8) in scenarios.iter().zip(items) {
        let mut cur_bal = *init_bal;
        let cur_act = *init_act;
        let mut eff_fn = |eff: &str, eargs: &[Value]| -> Result<Value, EvalError> {
            match eff {
                "load_account" => Ok(Value::Struct {
                    name: "Account".to_string(),
                    fields: vec![
                        ("balance".to_string(), Value::I64(cur_bal)),
                        ("active".to_string(), Value::I32(cur_act)),
                    ],
                }),
                "save_balance" => {
                    let Value::I64(nb) = eargs[1] else {
                        panic!("expected i64 new_bal");
                    };
                    cur_bal = nb;
                    Ok(Value::I32(1))
                }
                other => Err(EvalError::UnhandledEffect(other.to_string())),
            }
        };

        let val_args: Vec<Value> = args.iter().map(|&a| Value::I64(a)).collect();
        let ir = Outcome::from(eval_with_effects(&module, func, &val_args, &mut eff_fn));

        let v8_bal: i64 = raw_v8
            .split(r#""bal":""#)
            .nth(1)
            .expect("bal field")
            .split('"')
            .next()
            .expect("bal num")
            .parse()
            .expect("parse bal");
        assert_eq!(cur_bal, v8_bal, "state mismatch on {func}({args:?})");

        let arg_str: Vec<String> = args
            .iter()
            .map(|&a| format!("(i64_of_Z {})", format_z(a)))
            .collect();
        let init_state = format!(
            "(mk_Account (i64_of_Z {}) (i32_of_Z {}))",
            format_z(*init_bal),
            format_z(i64::from(*init_act))
        );
        let call = format!("{func} ledger_eff {} {init_state}", arg_str.join(" "));

        if *func == "withdraw_split" {
            match ir {
                Outcome::I64(v) => {
                    assert!(raw_v8.contains(&format!(r#""ok":"{v}""#)));
                    coq_checks.push(format!(
                        "match {call} with (Ok r, st) => andb (Z.eqb (bv_unsigned r) (bv_unsigned (i64_of_Z {}))) (Z.eqb (bv_unsigned (balance st)) (bv_unsigned (i64_of_Z {}))) | _ => false end",
                        format_z(v),
                        format_z(cur_bal)
                    ));
                }
                Outcome::Trap(EvalTrap::DivByZero) => {
                    assert!(raw_v8.contains(r#""trap":"div_by_zero""#));
                    coq_checks.push(format!(
                        "match {call} with (Err TrapDivByZero, st) => Z.eqb (bv_unsigned (balance st)) (bv_unsigned (i64_of_Z {})) | _ => false end",
                        format_z(cur_bal)
                    ));
                }
                other => panic!("unexpected withdraw_split outcome: {other:?}"),
            }
        } else {
            let Outcome::I64(v) = ir else {
                panic!("expected i64 outcome");
            };
            assert!(raw_v8.contains(&format!(r#""ok":"{v}""#)));
            coq_checks.push(format!(
                "let '(r, st) := {call} in andb (Z.eqb (bv_unsigned r) (bv_unsigned (i64_of_Z {}))) (Z.eqb (bv_unsigned (balance st)) (bv_unsigned (i64_of_Z {})))",
                format_z(v),
                format_z(cur_bal)
            ));
        }
    }

    let generated = emit_rocq_with_options(
        &module,
        RocqOptions::new().with_effects(EffectEncoding::Stateful),
    );
    run_coq_checks(&dir, "stateful_bank", &generated, &coq_checks);
}

/// All probes take 7 as input. Check the concrete Wasm result as well as both
/// translations: agreement between the evaluator and Rocq alone is not enough.
fn check_i32_probe(body: &str, expected: Outcome) {
    let wat = format!(r#"(module (func (export "probe") (param $t_0 i32) (result i32) {body}))"#);
    check_i32_module(&wat, expected);
}

fn check_i32_module(wat: &str, expected: Outcome) {
    let dir = TempDir::new("diff_stack");
    let args = vec![Value::I32(7)];
    let v8 = run_node_batch(&dir, wat, &[("probe", args.clone())], "{}");
    assert_eq!(v8, [expected]);
    let module = lift_wat(wat).unwrap();
    assert_eq!(Outcome::from(eval_pure(&module, "probe", &args)), expected);
    let call = "probe (i32_of_Z 7)";
    let check = if module.functions[0].can_trap {
        coq_expect_res_i32(call, expected)
    } else {
        coq_expect_pure_i32(call, expected)
    };
    run_coq_checks(&dir, "stack_probe", &emit_rocq(&module), &[check]);
}

#[test]
fn differential_select_evaluates_both_operands() {
    check_i32_probe(
        "local.get 0 i32.const 1 i32.const 0 i32.div_s i32.const 1 select",
        Outcome::Trap(EvalTrap::DivByZero),
    );
    check_i32_probe(
        "i32.const 1 i32.const 0 i32.rem_u local.get 0 i32.const 0 select (result i32)",
        Outcome::Trap(EvalTrap::DivByZero),
    );
    // Unlike select, a real if must not evaluate the untaken arm.
    check_i32_probe(
        "local.get 0 if (result i32) local.get 0 else i32.const 1 i32.const 0 i32.div_s end",
        Outcome::I32(7),
    );
    check_i32_probe(
        "local.get 0 if i32.const 1 i32.const 0 i32.div_s drop end local.get 0",
        Outcome::Trap(EvalTrap::DivByZero),
    );
}

#[test]
fn differential_discarded_stack_values_still_trap() {
    for exit in ["local.get 0 return", "local.get 0 br 0", "unreachable"] {
        check_i32_probe(
            &format!("i32.const 1 i32.const 0 i32.div_s {exit}"),
            Outcome::Trap(EvalTrap::DivByZero),
        );
    }
}

#[test]
fn differential_local_binding_does_not_capture_a_parameter() {
    check_i32_probe(
        "(local $t i32) local.get $t_0 i32.const 1 i32.add local.set $t local.get $t_0 local.get $t i32.add",
        Outcome::I32(15),
    );
    // Dropping a tee's stack copy must not rename the live local.
    check_i32_probe(
        "(local $t i32) local.get 0 i32.const 1 i32.add local.tee $t drop local.get $t",
        Outcome::I32(8),
    );
    // The later trap pass also creates a binder to unwrap the nullable ref.
    check_i32_module(
        r#"(module (type $Item (struct (field $n i32)))
            (func (export "probe") (param $_try_0 i32) (result i32) (local $x (ref null $Item))
              local.get 0 struct.new $Item local.set $x
              local.get $x struct.get $Item $n local.get $_try_0 i32.add))"#,
        Outcome::I32(14),
    );
}

#[test]
fn differential_internal_and_imported_calls_keep_wasm_order() {
    let wat = r#"(module
        (import "host" "first" (func $first (result i32)))
        (import "host" "second" (func $second (result i32)))
        (func $helper (result i32) call $first)
        (func (export "probe") (result i32) call $helper call $second i32.sub))"#;
    let dir = TempDir::new("diff_call_order");
    let imports = r#"(() => {
        let n = 0;
        return {host: {first: () => ++n, second: () => ++n}};
    })()"#;
    let v8 = run_node_batch(&dir, wat, &[("probe", vec![])], imports);
    assert_eq!(v8, [Outcome::I32(-1)]);
    let module = lift_wat(wat).unwrap();
    let mut trace = Vec::new();
    let result = eval_with_effects(&module, "probe", &[], &mut |name, _| {
        trace.push(name.to_owned());
        Ok(Value::I32(trace.len() as i32))
    });
    assert_eq!(trace, ["first", "second"]);
    assert_eq!(Outcome::from(result), v8[0]);

    let generated = emit_rocq_with_options(
        &module,
        RocqOptions::new().with_effects(EffectEncoding::Stateful),
    );
    // Record the call sequence in the decimal digits of the state.
    let check = "let eff : Effects (Z * Z) := mk_Effects
        (fun '(n, s) => (i32_of_Z (n + 1), (n + 1, s * 10 + 1)))
        (fun '(n, s) => (i32_of_Z (n + 1), (n + 1, s * 10 + 2))) in
        let '(r, (n, s)) := probe eff (0, 0) in
        andb (Z.eqb (bv_signed r) (-1)) (andb (Z.eqb n 2) (Z.eqb s 12))";
    run_coq_checks(&dir, "call_order", &generated, &[check.to_string()]);
}
