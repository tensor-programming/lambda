# `lambda`

A prototype Rust transpiler that lifts **WebAssembly (Core Wasm + WasmGC)** into a strongly-typed, homoiconic Lisp-like functional IR and emits **Lean 4** and **Rocq (Coq)** definitions for formal verification of business logic.

Side effects enter WebAssembly only through explicit host imports (`(import ...)`). `lambda` isolates those imports into an explicit `Effects` record so pure functions stay pure and effectful functions are parameterized over abstract effect implementations (mocks or contracts).

## Pipeline Architecture

```text
Source Language (Kotlin, Dart, OCaml, MoonBit, restricted Rust/TS, etc.)
        │
        ▼
  .wat / .wasm  (Core Wasm + WasmGC, explicit host imports)
        │
        ▼
  wasmparser::Validator + Lifter (src/lift.rs)   [fail-closed]
        │
        ▼
  Strongly-Typed Functional IR (src/ir.rs)
        │
        ├──► S-expression IR   (src/emit/sexp.rs)   -> *.sexp
        ├──► Lean 4            (src/emit/lean.rs)   -> *.lean
        └──► Rocq / Coq        (src/emit/rocq.rs)   -> *.v
```

See [docs/IR_SPEC.md](docs/IR_SPEC.md) for the IR grammar, effect propagation rules, and lowering table, and [docs/SELF_VALIDATION.md](docs/SELF_VALIDATION.md) for the IR type-checker, 3-way differential testing, and self-hosting viability notes.

## Quickstart & CLI Usage

Build, test, and lint:

```sh
cargo test
cargo clippy --all-targets
```

Transpile a `.wat` or `.wasm` file:

```sh
cargo run -- examples/bank.wat --target all -o target/out
```

Supported CLI options:

- `--target sexp|lean|rocq|all` (also accepts `coq` as an alias for `rocq`; defaults to `all`)
- `-o` / `--out-dir <dir>` (writes `<stem>.sexp`, `<stem>.lean`, `<stem>.v`; omits to print to stdout)
- `--standalone` (inlines `rocq/WasmBV.v` into the generated `.v` file so it compiles with no `WasmBV.vos` or `_CoqProject`)
- `--emit-prelude` (also writes `WasmBV.v` into `-o <dir>` for exporting outside this repository; omitted by default so it does not shadow `rocq/WasmBV.v` under `_CoqProject`)
- `--wit <file.wit>` (merges Component Model WIT domain type/effect definitions into a `.wat`/`.wasm` module; passing a `.wit` file directly as input emits its types and `Effects` record standalone)
- `--contracts <file.contracts>` (attaches formal `requires:` / `ensures(ret):` pre/post-conditions to host effects, emitted as `Record EffectsContract` in Rocq/Coq)
- `--effects stateless|stateful` (defaults to `stateless`; `stateful` encodes effectful functions in Rocq/Coq using `StateM S A` / `StateResM S A` over `Effects (S : Type)` while keeping pure functions unwrapped)

This repository includes a root [_CoqProject](_CoqProject) mapping `-Q rocq ""` and `-Q target/out ""` so VsCoq, CoqIDE, `rocq compile`, and `coqc` resolve `WasmBV` and generated modules automatically.

Verify the generated **Rocq 9 / VsCoq** modules and formal proofs:

```sh
rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
rocq compile -Q rocq "" -Q target/out "" target/out/bank.v
rocq compile -Q rocq "" -Q target/out "" examples/bank_proof.v
```

For quick VsCoq checking (generating `.vos` files):

```sh
rocq compile -vos -Q rocq "" rocq/WasmBV.v
```

Or with **Coq 8.20**:

```sh
coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
coqc -Q rocq "" -Q target/out "" target/out/bank.v
coqc -Q rocq "" -Q target/out "" examples/bank_proof.v
```

To compile a single file with **no** `WasmBV.vos` or `_CoqProject`:

```sh
cargo run -- examples/bank.wat --target rocq --standalone -o target/out
rocq compile target/out/bank.v   # or: coqc target/out/bank.v
```

You can also run the fixed-width bitvector examples:

```sh
cargo run -- examples/bv_ops.wat --target rocq -o target/out
rocq compile -Q rocq "" -Q target/out "" target/out/bv_ops.v
rocq compile -Q rocq "" -Q target/out "" examples/bv_proof.v
```

Verify the generated **Lean 4** module:

```sh
lean target/out/bank.lean
```

## Example Walkthrough (`examples/bank.wat`)

[examples/bank.wat](examples/bank.wat) defines a small banking rule using WasmGC and explicit host imports:

1. **Typed struct:** `(type $Account (struct (field $balance i64) (field $active i32)))` lowers to `structure Account` in Lean 4 and `Record Account` in Rocq/Coq.
2. **External side effects:** `(import "db" "load_account" ...)` and `(import "db" "save_balance" ...)` lower into an `Effects` record with one function field per import.
3. **Pure business logic:** `$can_withdraw` invokes no imports, so it stays a plain pure function in both targets (`can_withdraw (acct : Account) (amt : WasmI64)`).
4. **Effectful workflow:** `$withdraw` calls `$load_account` and `$save_balance`, so it receives `(eff : Effects)` as its first parameter. Any internal function that transitively calls an effectful function also receives `(eff : Effects)`.
5. **Identifiers preserved 1-to-1:** A pre-pass reads the Wasm `name` custom section so type, field, function, and local names survive into the IR, Lean 4, and Rocq/Coq outputs.

[examples/bank_proof.v](examples/bank_proof.v) verifies three theorems over the generated `target/out/bank.v` using exact 32-bit and 64-bit two's-complement bitvectors (`WasmBV`):

- `can_withdraw_spec`: `can_withdraw acct amt = i32_of_Z 1 <-> bv_unsigned (active acct) <> 0 /\ bv_signed amt > 0 /\ bv_signed (balance acct) >= bv_signed amt`
- `withdraw_inactive_fails`: for any `eff : Effects`, inactive accounts always return `i64_of_Z (-1)`
- `withdraw_nonnegative_when_allowed`: for any `eff : Effects`, allowed withdrawals return a non-negative signed 64-bit balance (no underflow/overflow)

[examples/bv_ops.wat](examples/bv_ops.wat) and [examples/bv_proof.v](examples/bv_proof.v) demonstrate wrapping 32-bit addition (`INT_MAX + 1 = INT_MIN`, `-1 + 1 = 0`), unsigned comparison (`0 <u -1`), and signed vs. unsigned right shifts (`-1 >>s 1 = -1`, `-1 >>u 1 = INT_MAX`).

## Supported Subset & Fail-Closed Design

Rather than silently approximating unsupported semantics, `src/lift.rs` returns `TranspileError::Unsupported` for anything outside its verified subset.

| Category                 | Supported                                                                                                          | Rejected (`TranspileError::Unsupported`)                                                                         |
| ------------------------ | ------------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------- |
| **Scalar types**         | `i32`, `i64`, empty/single-value results                                                                           | `f32`, `f64`, `v128`, multi-value returns                                                                        |
| **Arithmetic / bitwise** | `add`, `sub`, `mul`, `div_s`, `div_u`, `rem_s`, `rem_u`, `and`, `or`, `xor`, `shl`, `shr_s`, `shr_u`, `rotl`, `rotr`, `clz`, `ctz`, `popcnt` (`i32`/`i64`) | Floats |
| **Conversions**          | `i32.wrap_i64`, `i64.extend_i32_s`, `i64.extend_i32_u`, `i32.extend8_s`, `i32.extend16_s`, `i64.extend8_s`, `i64.extend16_s`, `i64.extend32_s` | Sign-reinterpret/float conversions |
| **Comparisons**          | `eq`, `ne`, `lt_s`, `le_s`, `gt_s`, `ge_s`, `lt_u`, `le_u`, `gt_u`, `ge_u`, `eqz` (`i32`/`i64`)                    | —                                                                                                                |
| **Traps**                | `div_s`/`div_u`/`rem_s`/`rem_u`, `unreachable`, `out_of_fuel`, `out_of_bounds`, `null_ref`, `cast_failure` (lowered into `WasmRes` monad only for functions that can trap/use fuel) | — |
| **Locals**               | `local.get`, `local.set`, `local.tee`, branch-scoped temporaries, live-out local mutation across blocks/branches/loops (via join-point CPS) | — |
| **Control flow**         | `block`, `loop`, `if`/`else`/`end`, `br`, `br_if`, `br_table`, `br_on_null`, `br_on_non_null`, `br_on_cast`, `return`, direct & mutual recursion (fuel-bounded `Fixpoint`), `select`, `typed_select`, `nop`, `drop`, direct `call` | `call_indirect` |
| **WasmGC types**         | Immutable `struct`, `struct.new`, `struct.get`, immutable `array` (`array.new`, `array.new_default`, `array.new_fixed`, `array.get`, `array.len`), recursive type groups (`rec`), nullable refs `(ref null $T)` (`ref.null`, `ref.is_null`, `ref.as_non_null`), 1-level empty-base subtype hierarchies (`ref.test`, `ref.cast`, `br_on_cast` lifted to tagged `VariantDef`) | Mutable struct/array fields (`struct.set`, `array.set`), packed fields (`i8`/`i16`), multi-level or non-empty-base subtyping, continuations, untyped refs |
| **Component Model (WIT)** | Zero-dependency `.wit` parser (`src/wit.rs`) for `package`, `interface`, `record`, `variant`, `enum`, `type` aliases, `func`, `bool`, ints, `string`, `option<T>`, `list<T>`, `result<T, E>` | Resources, streams, futures, worlds with imports/exports wiring |
| **Host boundary**        | Function imports lifted to `Effects`                                                                               | Non-function imports (memory, tables, globals)                                                                   |
| **Memory & globals**     | None (pure value + WasmGC model)                                                                                   | Linear memory sections/loads/stores, global sections/ops                                                         |

## Current Limitations & Trust Model

`lambda` sits in your **Trusted Computing Base (TCB)**: a Lean 4 or Rocq proof guarantees properties of the *generated* functional model, not automatically of the original binary unless the translation preserves semantics faithfully.

Key prototype limitations to keep in mind:

- **Fixed-width bitvectors and trap monad in Rocq, unbounded `Int` in Lean:** Rocq/Coq models `WasmI32`/`WasmI64` as exact modular bitvectors (`bv 32`, `bv 64`) and trapping ops (`div`/`rem`, `unreachable`) in the `WasmRes` monad via [rocq/WasmBV.v](rocq/WasmBV.v). Lean 4 is still on the placeholder `Int` path and has not yet been migrated to `BitVec 32` / `BitVec 64` or `Except Trap`.
- **Effect encoding (`stateless` vs. `stateful`):** By default (`--effects stateless`), imported effects are modeled as pure functions (`eff.load_account id`). Pass `--effects stateful` to lower effectful functions into `StateM S A` / `StateResM S A` (`Effects (S : Type)`), capturing sequential state updates across effects (e.g., `save_balance` affecting a subsequent `load_account`). Pure functions remain unwrapped in both modes.
- **Conditional guarantees:** Proofs over effectful functions hold *assuming* the real host implementations satisfy whatever contracts or preconditions you assume in your proof.
- **Lean output verification:** `target/out/bank.v`, `target/out/bv_ops.v`, `examples/bank_proof.v`, and `examples/bv_proof.v` have been verified with `coqc` (Coq 8.20.1). `target/out/bank.lean` compiled in the Lean playground with no errors.

## Next Steps & Things Still Required

### Phase 1: Exact Wasm Semantics
- [x] Replace unbounded `Z` in Rocq/Coq with fixed-width bitvectors (`bv 32` / `bv 64` in [rocq/WasmBV.v](rocq/WasmBV.v)).
- [x] Add unsigned arithmetic/comparisons (`div_u`, `rem_u`, `lt_u`, `le_u`, `gt_u`, `ge_u`) and shifts (`shl`, `shr_s`, `shr_u`).
- [x] Add rotates (`rotl`, `rotr`), bit-counts (`clz`, `ctz`, `popcnt`), and integer conversions/extensions (`i32.wrap_i64`, `i64.extend_i32_s`, `i64.extend_i32_u`, `extend8_s`/`16_s`/`32_s`).
- [x] Model Wasm traps (`div`/`rem` by zero, `INT_MIN / -1`, `unreachable`) explicitly via the `WasmRes` trap monad in Rocq/Coq (with transitive `can_trap` propagation so pure non-trapping functions stay unwrapped).
- [ ] Replace unbounded `Int` in Lean 4 with fixed-width `BitVec 32` / `BitVec 64` and `Except Trap`.

### Phase 2: Control Flow & Termination
- [x] Support structured `block`, `br`, `br_if`, `br_table`, and early `return` by lowering them to join-point continuations (`LetFun`/`CallCont`) with dead-continuation elimination and single-call inlining, keeping straight-line `if`/`else` in direct style.
- [x] Support cross-branch local mutation by passing live-out mutated locals explicitly into join-point continuations.
- [x] Support `loop` (including nested loops) and direct/mutual recursion using explicit fuel-bounded `Fixpoint` / `let fix` definitions returning `WasmRes` (`TrapOutOfFuel` on exhaustion), so Rocq/Coq accepts every function as structurally terminating.

### Phase 3: Richer Types & Component Model (WIT)
- [x] Support WasmGC immutable `array` types (`array.new`, `array.new_default`, `array.new_fixed`, `array.get`, `array.len`), recursive type groups (`rec` → `Inductive` + projections in Rocq), nullable references `(ref null $T)` (`option`, `ref.null`, `ref.is_null`, `ref.as_non_null`, `br_on_null`, `br_on_non_null`), and 1-level empty-base subtype hierarchies lifted to algebraic `VariantDef` tagged unions (`ref.test`, `ref.cast`, `br_on_cast`), failing closed on multi-level/non-empty-base subtyping.
- [x] Zero-dependency WebAssembly Component Model (WIT) metadata parser ([src/wit.rs](src/wit.rs), CLI `.wit` input & `--wit <file.wit>`) mapping `bool`, `string`, `option<T>`, `result<T, E>` (`WitResult`), `record`, `variant`, `enum`, and `list<T>` to idiomatic Rocq/Coq ADTs.
- [x] Hardened `sanitize_ident` (Rocq/Lean/prelude keyword escaping with `w_` prefix) and `NameScope` collision disambiguation.

### Phase 4: Effect Contracts & Stateful Effects
- [x] Contract/specification annotation format (`.contracts`, parsed by [src/contracts.rs](src/contracts.rs) via `--contracts <file.contracts>`) attaching `requires:` / `ensures(ret):` pre/post-conditions to `Effects` fields and emitting `Record EffectsContract` alongside `Record Effects` in Rocq/Coq.
- [x] Optional stateful/monadic effect encoding (`--effects stateful`) using `StateM` and `StateResM` in [rocq/WasmBV.v](rocq/WasmBV.v) (with axiom-free monad laws), allowing sequential effects (`save_balance` → `load_account`) to thread external state while keeping pure functions unwrapped. See [examples/stateful_bank.wat](examples/stateful_bank.wat), [examples/stateful_bank.contracts](examples/stateful_bank.contracts), and [examples/stateful_bank_proof.v](examples/stateful_bank_proof.v).
- [ ] (Optional / deferred) Add a Lean 4 companion proof (`examples/bank_proof.lean`) mirroring [examples/bank_proof.v](examples/bank_proof.v).

### Phase 5: 1-to-1 Soundness & Verification Infrastructure
- [x] Automatic internal IR type-checker/self-validator ([src/check.rs](src/check.rs)) invoked at the end of `lift_wasm`.
- [x] Three-way differential testing ([tests/differential.rs](tests/differential.rs)): compares real Wasm execution in V8 (`node`), the pure-Rust IR evaluator ([src/eval.rs](src/eval.rs)), and generated Rocq/Coq (`coqc` + `vm_compute`) across all seven example `.wat` modules (`bank`, `bv_ops`, `traps_and_conv`, `control_flow`, `loops`, `phase3_types`, and stateful `stateful_bank`).
- [ ] Preserve source-span / debug-info mappings from `.wasm` (DWARF / custom sections) through the IR into comments/metadata in `.lean` and `.v` files.
- [ ] Set up CI checks running `cargo test`, `cargo clippy`, `coqc`/`rocq`, `lean`, and differential tests automatically on every change.

### Regenerating All Example Files

Whenever the transpiler changes, regenerate every example output into `target/out/`:

```sh
cargo run -- examples/bank.wat --target all -o target/out
cargo run -- examples/bv_ops.wat --target all -o target/out
cargo run -- examples/traps_and_conv.wat --target all -o target/out
cargo run -- examples/control_flow.wat --target all -o target/out
cargo run -- examples/loops.wat --target all -o target/out
cargo run -- examples/phase3_types.wat --target all -o target/out
cargo run -- examples/domain.wit --target all -o target/out
cargo run -- examples/stateful_bank.wat --contracts examples/stateful_bank.contracts --effects stateful --target all -o target/out
```

### Phase 6: Real-World Language Frontends
- Document and test end-to-end recipes compiling real languages into `lambda`'s supported subset:
  - **WasmGC languages:** Kotlin, Dart, OCaml, MoonBit, Grain.
  - **Core Wasm languages:** strictly pure subsets of Rust, TypeScript/AssemblyScript, or C without linear memory allocation.

## Project Layout

- [_CoqProject](_CoqProject) — Rocq/Coq loadpath configuration (`-Q rocq ""`, `-Q target/out ""`)
- [rocq/WasmBV.v](rocq/WasmBV.v) — self-contained fixed-width 32/64-bit bitvector prelude
- [src/](src/) — Rust lifter (`lift.rs`), WIT parser (`wit.rs`), effect contracts parser (`contracts.rs`), IR self-validator (`check.rs`), exact IR evaluator (`eval.rs`), typed IR (`ir.rs`), and S-expression / Lean 4 / Rocq emitters
- [tests/](tests/) — integration tests (`transpile.rs`) and 3-way V8/IR/Rocq differential tests (`differential.rs`)
- [examples/](examples/) — `bank.wat`, `bank.contracts`, `bank_proof.v`, `bv_ops.wat`, `bv_proof.v`, `traps_and_conv.wat`, `traps_and_conv_proof.v`, `control_flow.wat`, `control_flow_proof.v`, `loops.wat`, `loops_proof.v`, `phase3_types.wat`, `phase3_types_proof.v`, `domain.wit`, `domain_proof.v`, `stateful_bank.wat`, `stateful_bank.contracts`, and `stateful_bank_proof.v`
- [docs/IR_SPEC.md](docs/IR_SPEC.md) — IR grammar and lowering specification
- [docs/SELF_VALIDATION.md](docs/SELF_VALIDATION.md) — self-validation tiers and self-hosting viability analysis
