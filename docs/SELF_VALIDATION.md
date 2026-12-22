# Self-Validation & Trust Reduction

`lambda` sits inside the Trusted Computing Base (TCB): a proof in Rocq/Coq (or Lean 4) only guarantees properties of the **generated** functional model. This document describes how `lambda` validates itself today and what would be required for full self-hosting or mechanized soundness.

## Tier 1 — Implemented Today

### 1. Automatic IR Self-Validation (`src/check.rs`)
Every call to `lift_wasm` (and `lift_wat`) automatically runs `lambda::check::validate_module(&module)?` before returning a `Module` or emitting any output. It checks:

- Unique struct, effect, and function names; valid struct type references and exports.
- Exact static typing across every expression (`Var`, `Let`, `BinOp`, `UnOp`, `If`, `Switch`, `LetFun`, `CallCont`, `StructNew`, `StructGet`, `Call`, `EffectCall`, `Trap`, `Ok`, `TryLet`).
- Sound `can_trap` stratification: non-trapping functions cannot contain `Trap`, `Ok`, `TryLet`, trapping `BinOp`s (`div`/`rem`), or calls to trapping functions; trapping functions must wrap pure results in `Ok` and bind trapping calls via `TryLet`.
- Sound `uses_effects` stratification: non-effectful functions cannot invoke `EffectCall` or call effectful functions.

### 2. Three-Way Differential Testing (`tests/differential.rs`)
Every example module (`bank.wat`, `bv_ops.wat`, `traps_and_conv.wat`, `control_flow.wat`) is evaluated on identical edge-case and deterministic pseudo-random inputs across **three independent oracles**:

1. **Real WebAssembly (V8 via `node`):** compiles each `.wat` to `.wasm` and runs it in V8 (including WasmGC `$Account` structs and mocked `db` host imports).
2. **Pure-Rust IR Evaluator (`src/eval.rs`):** executes the lifted, self-validated `ir::Module` directly using exact 32/64-bit two's-complement semantics.
3. **Generated Rocq/Coq (`coqc` + `vm_compute`):** compiles `rocq/WasmBV.v` and the generated `.v` modules in an isolated temporary directory and discharges `Example diff_check_N : (...) = true` proofs for every vector, including `Err TrapDivByZero`, `Err TrapIntOverflow`, `Err TrapUnreachable`, and mock `Effects`.

If a lifter or emitter bug introduces any divergence in wrapping arithmetic, unsigned/signed comparison, shifts, rotates, bit-counts, sign extension, `br_table` dispatch, continuation inlining, live-out local mutation, or trap propagation, `cargo test` fails immediately.

## Tier 2 — Near-Term Validation (Viable Next)

- **Per-run translation validation:** For each transpiled module, emit an optional proof script checking structural invariants or evaluating test vectors inside Rocq/Coq automatically.
- **Verify pure WasmGC sub-kernels of `lambda`:** Small self-contained validation helpers (e.g., bit/index math or state-machine tables) written in a pure WasmGC subset can be transpiled and proved with `lambda` itself.

## Tier 3 — Full Self-Hosting (Not Yet Viable)

Compiling `lambda` itself (written in Rust) through `lambda` is **not currently viable** for the following concrete reasons:

1. **Linear memory & heap allocation:** Rust compiles `Vec`, `String`, `HashMap`, `BTreeSet`, and `Box` to Core Wasm linear memory (`i32.load` / `i32.store`), which `lambda` intentionally rejects fail-closed.
2. **Unsupported parser dependencies:** `wasmparser` and `wat` use byte slices, dynamic dispatch (`call_indirect`), mutable tables, and linear memory.
3. **Unbounded loops and recursion:** Both `parse_stmts`, the recursive CPS lifter, and the fixed-point propagation loops rely on `loop` and general recursion, which are not yet supported in `lambda`'s total functional subset.
4. **Richer algebraic types:** `lambda`'s AST relies heavily on recursive enums (`Expr`, `Stmt`), whereas `lambda` currently supports only flat immutable WasmGC `struct`s (no `array`, `rec` groups, or tagged unions/variants).

### Realistic Long-Term Paths to Strong Self-Verification

1. **Mechanized soundness proof (strongest guarantee):** Formalize `lambda`'s lifting pass directly against **WasmCert-Coq** (the mechanized WebAssembly semantics in Rocq) and prove semantics preservation once, covering every input module.
2. **Clean WasmGC rewrite of a minimal verifier core:** Once `lambda` supports WasmGC `array`, recursive type groups, variants, and fuel-bounded `loop`s, rewrite a small pure core in a WasmGC language (e.g., MoonBit, OCaml, or Kotlin) and transpile that core through `lambda`.
