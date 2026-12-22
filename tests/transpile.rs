//! Integration tests for lifting, WIT parsing, effect contracts, and code emission.

use lambda::{
    EffectEncoding, RocqOptions, TranspileError, apply_contracts, emit_lean, emit_rocq,
    emit_rocq_standalone, emit_rocq_with_options, emit_sexp, lift_wat, merge_wit, parse_wit,
};

const BANK_WAT: &str = include_str!("../examples/bank.wat");
const BANK_CONTRACTS: &str = include_str!("../examples/bank.contracts");
const BV_OPS_WAT: &str = include_str!("../examples/bv_ops.wat");
const TRAPS_AND_CONV_WAT: &str = include_str!("../examples/traps_and_conv.wat");
const CONTROL_FLOW_WAT: &str = include_str!("../examples/control_flow.wat");
const LOOPS_WAT: &str = include_str!("../examples/loops.wat");
const PHASE3_TYPES_WAT: &str = include_str!("../examples/phase3_types.wat");
const DOMAIN_WIT: &str = include_str!("../examples/domain.wit");
const STATEFUL_BANK_WAT: &str = include_str!("../examples/stateful_bank.wat");
const STATEFUL_BANK_CONTRACTS: &str = include_str!("../examples/stateful_bank.contracts");

#[test]
fn lifts_bank_wasmgc_module_and_propagates_effects() {
    let module = lift_wat(BANK_WAT).expect("bank.wat should lift cleanly");

    assert_eq!(module.structs.len(), 1);
    assert_eq!(module.structs[0].name, "Account");
    assert_eq!(module.structs[0].fields.len(), 2);
    assert_eq!(module.structs[0].fields[0].name, "balance");
    assert_eq!(module.structs[0].fields[1].name, "active");

    assert_eq!(module.effects.len(), 2);
    assert_eq!(module.effects[0].module, "db");
    assert_eq!(module.effects[0].name, "load_account");
    assert_eq!(module.effects[1].module, "db");
    assert_eq!(module.effects[1].name, "save_balance");

    let can_withdraw = module
        .functions
        .iter()
        .find(|f| f.name == "can_withdraw")
        .expect("can_withdraw should exist");
    assert!(!can_withdraw.uses_effects, "can_withdraw must stay pure");
    assert!(!can_withdraw.can_trap, "can_withdraw must stay non-trapping");

    let withdraw = module
        .functions
        .iter()
        .find(|f| f.name == "withdraw")
        .expect("withdraw should exist");
    assert!(withdraw.uses_effects, "withdraw must be marked effectful");
    assert!(!withdraw.can_trap, "withdraw must stay non-trapping");
}

#[test]
fn emits_sexp_lean_and_rocq_outputs() {
    let module = lift_wat(BANK_WAT).expect("bank.wat should lift cleanly");

    let sexp = emit_sexp(&module);
    assert!(sexp.contains("(struct Account (balance i64) (active i32))"));
    assert!(sexp.contains("(effect db/load_account"));
    assert!(sexp.contains("(def can_withdraw"));
    assert!(sexp.contains("(def-eff withdraw"));

    let lean = emit_lean(&module);
    assert!(lean.contains("structure Account where"));
    assert!(lean.contains("structure Effects where"));
    assert!(lean.contains("def can_withdraw (acct : Account) (amt : WasmI64) : WasmI32 :="));
    assert!(lean.contains("def withdraw (eff : Effects) (acct_id : WasmI64) (amt : WasmI64) : WasmI64 :="));

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("Require Import WasmBV."));
    assert!(rocq.contains("Record Account := mk_Account {"));
    assert!(rocq.contains("Record Effects := mk_Effects {"));
    assert!(rocq.contains("Definition can_withdraw (acct : Account) (amt : WasmI64) : WasmI32 :="));
    assert!(rocq.contains("Definition withdraw (eff : Effects) (acct_id : WasmI64) (amt : WasmI64) : WasmI64 :="));
    assert!(rocq.contains("bv_and"));
    assert!(rocq.contains("bv_ge_s"));
    assert!(rocq.contains("(i64_of_Z (-1))"));
    assert!(
        rocq.lines().any(|line| {
            line.trim_start().starts_with("let _res_")
                && line.contains(": WasmI32 := (save_balance eff ")
        }),
        "dropped save_balance result should be prefixed with _"
    );
}

#[test]
fn rejects_linear_memory_fail_closed() {
    let wat = r#"
        (module
          (memory 1)
          (func (export "read") (param i32) (result i32)
            (i32.load (local.get 0))))
    "#;
    let err = lift_wat(wat).expect_err("linear memory must be rejected");
    assert!(
        matches!(err, TranspileError::Unsupported { feature: "linear-memory", .. }),
        "unexpected error: {err:?}"
    );
}

#[test]
fn lifts_pure_scalars_locals_select_and_if() {
    let wat = r#"
        (module
          (func $clamp_min (export "clamp_min") (param $x i32) (param $lo i32) (result i32)
            (local $tmp i32)
            (local.set $tmp (i32.add (local.get $x) (i32.const 1)))
            (select
              (local.get $tmp)
              (local.get $lo)
              (i32.ge_s (local.get $tmp) (local.get $lo)))))
    "#;
    let module = lift_wat(wat).expect("scalar module should lift");
    assert_eq!(module.functions.len(), 1);
    assert!(!module.functions[0].uses_effects);

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("Definition clamp_min"));
    assert!(rocq.contains("bv_ge_s"));
}

#[test]
fn lifts_bitvec_unsigned_and_shift_ops() {
    let module = lift_wat(BV_OPS_WAT).expect("bv_ops.wat should lift cleanly");
    assert_eq!(module.functions.len(), 4);

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("bv_add"));
    assert!(rocq.contains("bv_lt_u"));
    assert!(rocq.contains("bv_shr_s"));
    assert!(rocq.contains("bv_shr_u"));

    let sexp = emit_sexp(&module);
    assert!(sexp.contains("i32.lt_u"));
    assert!(sexp.contains("i32.shr_s"));
    assert!(sexp.contains("i32.shr_u"));
}

#[test]
fn emits_standalone_rocq_without_external_import() {
    let module = lift_wat(BANK_WAT).expect("bank.wat should lift cleanly");
    let standalone = emit_rocq_standalone(&module);
    assert!(standalone.contains("Record bv"));
    assert!(standalone.contains("Definition can_withdraw"));
    assert!(standalone.contains("Definition withdraw"));
    assert!(!standalone.contains("Require Import WasmBV."));
}

#[test]
fn lifts_traps_rotates_bitcounts_and_conversions() {
    let module = lift_wat(TRAPS_AND_CONV_WAT).expect("traps_and_conv.wat should lift cleanly");

    let is_trapping = |name: &str| {
        module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing function {name}"))
            .can_trap
    };

    assert!(is_trapping("safe_div_u"));
    assert!(is_trapping("checked_div_s"));
    assert!(is_trapping("checked_rem_s"));
    assert!(is_trapping("div_plus_one"));
    assert!(is_trapping("require_nonneg"));

    assert!(!is_trapping("rotl_i32"));
    assert!(!is_trapping("rotr_i32"));
    assert!(!is_trapping("clz_i32"));
    assert!(!is_trapping("ctz_i32"));
    assert!(!is_trapping("popcnt_i32"));
    assert!(!is_trapping("roundtrip_s"));
    assert!(!is_trapping("roundtrip_u"));
    assert!(!is_trapping("sign_ext8"));

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("WasmRes WasmI32"));
    assert!(rocq.contains("wasm_bind"));
    assert!(rocq.contains("(Err TrapUnreachable)"));
    assert!(rocq.contains("bv_rotl"));
    assert!(rocq.contains("bv_rotr"));
    assert!(rocq.contains("bv_clz"));
    assert!(rocq.contains("bv_ctz"));
    assert!(rocq.contains("bv_popcnt"));
    assert!(rocq.contains("i32_wrap_i64"));
    assert!(rocq.contains("i64_extend_i32_s"));
    assert!(rocq.contains("i64_extend_i32_u"));
    assert!(rocq.contains("i32_extend8_s"));

    let sexp = emit_sexp(&module);
    assert!(sexp.contains("(def-trap checked_div_s"));
    assert!(sexp.contains("(try-let "));
    assert!(sexp.contains("(trap unreachable)"));
    assert!(sexp.contains("i32.wrap_i64"));
}

#[test]
fn propagates_traps_transitively() {
    let wat = r#"
        (module
          (func $inner (param $a i32) (param $b i32) (result i32)
            (i32.div_u (local.get $a) (local.get $b)))
          (func $outer (export "outer") (param $a i32) (param $b i32) (result i32)
            (i32.add (call $inner (local.get $a) (local.get $b)) (i32.const 1))))
    "#;
    let module = lift_wat(wat).expect("transitive trap module should lift");
    let inner = module.functions.iter().find(|f| f.name == "inner").unwrap();
    let outer = module.functions.iter().find(|f| f.name == "outer").unwrap();
    assert!(inner.can_trap);
    assert!(outer.can_trap);

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("Definition outer (a : WasmI32) (b : WasmI32) : WasmRes WasmI32 :="));
    assert!(rocq.contains("wasm_bind ((inner a b))"));
}

#[test]
fn lifts_structured_control_flow_and_live_out_locals() {
    let module = lift_wat(CONTROL_FLOW_WAT).expect("control_flow.wat should lift cleanly");

    let is_trapping = |name: &str| {
        module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing function {name}"))
            .can_trap
    };

    assert!(!is_trapping("guard_return"));
    assert!(!is_trapping("classify"));
    assert!(!is_trapping("early_exit"));
    assert!(!is_trapping("abs_plus_one"));
    assert!(!is_trapping("branch_mut_local"));
    assert!(is_trapping("safe_div_early_return"));

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("match bv_unsigned"));
    assert!(rocq.contains("Definition safe_div_early_return (a : WasmI32) (b : WasmI32) : WasmRes WasmI32 :="));

    let sexp = emit_sexp(&module);
    assert!(sexp.contains("(switch (result i32)"));
    assert!(sexp.contains("(def-trap safe_div_early_return"));

    // Confirm bank.wat stays in clean direct style with no continuation boilerplate.
    let bank = lift_wat(BANK_WAT).expect("bank.wat should lift cleanly");
    let bank_rocq = emit_rocq(&bank);
    assert!(!bank_rocq.contains("let k_"));
}

#[test]
fn lifts_loops_direct_and_mutual_recursion() {
    let module = lift_wat(LOOPS_WAT).expect("loops.wat should lift cleanly");

    let func = |name: &str| {
        module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing function {name}"))
    };

    for name in [
        "sum_to_n",
        "first_ge_ten",
        "nested_mul",
        "fact",
        "is_even",
        "is_odd",
        "fact_plus_one",
    ] {
        assert!(func(name).uses_fuel, "{name} should require fuel");
        assert!(func(name).can_trap, "{name} should imply can_trap");
    }

    assert!(!func("sum_to_n").is_recursive);
    assert!(!func("fact_plus_one").is_recursive);
    assert!(func("fact").is_recursive);
    assert!(func("is_even").is_recursive);
    assert!(func("is_odd").is_recursive);

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("let fix loop_"));
    assert!(rocq.contains("TrapOutOfFuel"));
    assert!(rocq.contains("Fixpoint fact"));
    assert!(rocq.contains("Fixpoint is_even"));
    assert!(rocq.contains("with is_odd"));

    let sexp = emit_sexp(&module);
    assert!(sexp.contains("(let-fix "));
    assert!(sexp.contains("(jump-loop "));
}

#[test]
fn propagates_effects_transitively() {
    let wat = r#"
        (module
          (import "env" "get_rate" (func $get_rate (result i64)))
          (func $compute_fee (param $amt i64) (result i64)
            (i64.mul (local.get $amt) (call $get_rate)))
          (func $total (export "total") (param $amt i64) (result i64)
            (i64.add (local.get $amt) (call $compute_fee (local.get $amt)))))
    "#;
    let module = lift_wat(wat).expect("transitive effect module should lift");
    let compute_fee = module
        .functions
        .iter()
        .find(|f| f.name == "compute_fee")
        .expect("compute_fee");
    let total = module
        .functions
        .iter()
        .find(|f| f.name == "total")
        .expect("total");
    assert!(compute_fee.uses_effects);
    assert!(total.uses_effects);

    let lean = emit_lean(&module);
    assert!(lean.contains("(compute_fee eff amt)"));
}

#[test]
fn lifts_phase3_arrays_rec_structs_variants_and_keywords() {
    let module = lift_wat(PHASE3_TYPES_WAT).expect("phase3_types.wat should lift cleanly");

    let node = module
        .structs
        .iter()
        .find(|s| s.name == "Node")
        .expect("Node struct");
    assert!(node.is_recursive, "Node must be marked recursive");

    let shape = module
        .variants
        .iter()
        .find(|v| v.name == "Shape")
        .expect("Shape variant");
    assert_eq!(shape.cases.len(), 2);

    let func = |name: &str| {
        module
            .functions
            .iter()
            .find(|f| f.name == name)
            .unwrap_or_else(|| panic!("missing function {name}"))
    };

    assert!(!func("make_arr_len").can_trap);
    assert!(func("fixed_arr_get").can_trap);
    assert!(func("sum_array").uses_fuel);
    assert!(func("sum_array").can_trap);
    assert!(func("list_sum").is_recursive);
    assert!(func("list_sum").uses_fuel);
    assert!(!func("is_circle").can_trap);
    assert!(func("circle_radius").can_trap);
    assert!(!func("shape_score").can_trap);

    let rocq = emit_rocq(&module);
    assert!(rocq.contains("Inductive Node : Type :="));
    assert!(rocq.contains("Inductive Shape : Type :="));
    assert!(rocq.contains("wasm_array_new"));
    assert!(rocq.contains("wasm_array_len"));
    assert!(rocq.contains("wasm_array_get"));
    assert!(emit_rocq_standalone(&module).contains("TrapOutOfBounds"));
    assert!(rocq.contains("TrapCastFailure"));
    assert!(rocq.contains("Definition keyword_collision (w_match : WasmI32) (w_end : WasmI32) (foo_bar : WasmI32) (foo_bar_1 : WasmI32)"));

    let sexp = emit_sexp(&module);
    assert!(sexp.contains("(struct-rec Node"));
    assert!(sexp.contains("(variant Shape"));
    assert!(sexp.contains("(array.new_fixed i32"));
    assert!(sexp.contains("(match-option"));
    assert!(sexp.contains("(match-variant"));

    let lean = emit_lean(&module);
    assert!(lean.contains("inductive Node where"));
    assert!(lean.contains("inductive Shape where"));
}

#[test]
fn parses_and_merges_domain_wit() {
    let wit_module = parse_wit(DOMAIN_WIT).expect("domain.wit should parse cleanly");
    assert_eq!(wit_module.structs.len(), 1);
    assert_eq!(wit_module.structs[0].name, "account_info");
    assert_eq!(wit_module.variants.len(), 2);
    assert_eq!(wit_module.effects.len(), 2);

    let rocq = emit_rocq(&wit_module);
    assert!(rocq.contains("Inductive account_status : Type :="));
    assert!(rocq.contains("Inductive tx_error : Type :="));
    assert!(rocq.contains("owner : string;"));
    assert!(rocq.contains("(option account_info)"));
    assert!(rocq.contains("(list WasmI32)"));
    assert!(rocq.contains("(WitResult WasmI64 tx_error)"));

    let sexp = emit_sexp(&wit_module);
    assert!(sexp.contains("(variant account_status"));
    assert!(sexp.contains("(effect ledger/apply_debit"));

    let mut bank = lift_wat(BANK_WAT).expect("bank.wat should lift");
    merge_wit(&mut bank, DOMAIN_WIT).expect("merge_wit should succeed");
    assert!(bank.variants.iter().any(|v| v.name == "account_status"));
}

#[test]
fn emits_stateless_and_stateful_effect_contracts_in_rocq() {
    let mut bank = lift_wat(BANK_WAT).expect("bank.wat should lift");
    apply_contracts(&mut bank, BANK_CONTRACTS).expect("bank.contracts should apply");

    let stateless_rocq = emit_rocq(&bank);
    assert!(stateless_rocq.contains("Record EffectsContract (eff : Effects) : Prop"));
    assert!(stateless_rocq.contains("load_account_spec : forall (id : WasmI64)"));
    assert!(stateless_rocq.contains("save_balance_spec : forall (id : WasmI64) (new_bal : WasmI64)"));

    let sexp = emit_sexp(&bank);
    assert!(sexp.contains("(requires \"bv_unsigned id <> 0\")"));
    assert!(sexp.contains("(ensures (acct) \"bv_signed (balance acct) >= 0\")"));

    let mut stateful = lift_wat(STATEFUL_BANK_WAT).expect("stateful_bank.wat should lift");
    apply_contracts(&mut stateful, STATEFUL_BANK_CONTRACTS)
        .expect("stateful_bank.contracts should apply");
    let stateful_rocq = emit_rocq_with_options(
        &stateful,
        RocqOptions {
            standalone: false,
            effects: EffectEncoding::Stateful,
        },
    );
    assert!(stateful_rocq.contains("Record Effects (S : Type) := mk_Effects {"));
    assert!(stateful_rocq.contains("Record EffectsContract (S : Type) (eff : Effects S) : Prop"));
    assert!(stateful_rocq.contains("Definition can_withdraw (acct : Account) (amt : WasmI64) : WasmI32 :="));
    assert!(stateful_rocq.contains("Definition withdraw_once {S : Type} (eff : Effects S)"));
    assert!(stateful_rocq.contains(": StateM S WasmI64 :="));
    assert!(stateful_rocq.contains("Definition withdraw_split {S : Type} (eff : Effects S)"));
    assert!(stateful_rocq.contains(": StateResM S WasmI64 :="));
    assert!(stateful_rocq.contains("state_bind"));
    assert!(stateful_rocq.contains("state_res_bind"));
}
