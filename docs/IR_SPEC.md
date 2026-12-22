# Typed Functional IR Specification

This document specifies the intermediate representation defined in [src/ir.rs](../src/ir.rs), its S-expression syntax emitted by [src/emit/sexp.rs](../src/emit/sexp.rs), its effect propagation rule, and its lowering to Lean 4 ([src/emit/lean.rs](../src/emit/lean.rs)) and Rocq/Coq ([src/emit/rocq.rs](../src/emit/rocq.rs)).

## Design Goals

- **Strongly typed:** Every type, binding, struct field, effect signature, and function signature carries an explicit static type.
- **Homoiconic:** Represented as simple Lisp-like S-expressions for easy inspection, transformation, and future proof-tooling passes.
- **Pure core with explicit effects:** Side effects are never implicit. Host imports become `effect` declarations, and effectful functions are marked distinctly (`def-eff`).
- **1-to-1 structural correspondence:** Names and function boundaries map directly from the Wasm input (using the `name` custom section when present) to the generated prover code.

## Types (`Ty`)

| IR Syntax | Rust Variant | Description |
| --- | --- | --- |
| `i32` | `Ty::I32` | 32-bit integer scalar (`WasmI32 := bv 32` in Rocq/Coq; `Int` in Lean 4 prototype) |
| `i64` | `Ty::I64` | 64-bit integer scalar (`WasmI64 := bv 64` in Rocq/Coq; `Int` in Lean 4 prototype) |
| `bool` | `Ty::Bool` | Boolean type (reserved for future typed boolean operations / WIT) |
| `unit` | `Ty::Unit` | Unit type for void-returning functions |
| `(ref Name)` | `Ty::Struct(Name)` | Immutable WasmGC struct reference |

## Module Items (`Module`)

```lisp
(module
  (struct Account (balance i64) (active i32))
  (effect db/load_account ((p0 i64)) (ref Account))
  (effect db/save_balance ((p0 i64) (p1 i64)) i32)
  (def can_withdraw ((acct (ref Account)) (amt i64)) i32
    ...)
  (def-eff withdraw ((acct_id i64) (amt i64)) i64
    ...)
  (export "can_withdraw" can_withdraw)
  (export "withdraw" withdraw)
)
```

- `(struct Name (field ty) ...)` — lifted from a WasmGC `struct` type with immutable value/ref fields.
- `(effect mod/name ((p0 ty) ...) ret)` — lifted from a Wasm function import `(import "mod" "name" (func ...))`.
- `(def name ((p ty) ...) ret expr)` — pure non-trapping function (`uses_effects = false`, `can_trap = false`).
- `(def-eff name ((p ty) ...) ret expr)` — effectful non-trapping function (`uses_effects = true`, `can_trap = false`); receives `(eff : Effects)` in Lean 4 / Rocq.
- `(def-trap name ((p ty) ...) (res ret) expr)` — pure trapping function (`uses_effects = false`, `can_trap = true`); returns `WasmRes ret` in Rocq.
- `(def-eff-trap name ((p ty) ...) (res ret) expr)` — effectful trapping function (`uses_effects = true`, `can_trap = true`).
- `(export "export_name" internal_name)` — records exported function mappings.

## Expressions (`Expr`)

| Form | S-expression Syntax | Notes |
| --- | --- | --- |
| Integer literal | `(i32.const n)` / `(i64.const n)` | Stores source width (`IntWidth`) and signed `i64` value |
| Variable | `name` | Parameter or `let`-bound local |
| Let binding | `(let (name ty) value body)` | Immutable ANF binding preserving evaluation order |
| Binary op | `(<w>.<op> lhs rhs)` | `<w>` ∈ `{i32, i64}`; `<op>` ∈ `{add, sub, mul, div_s, div_u, rem_s, rem_u, and, or, xor, shl, shr_s, shr_u, rotl, rotr, eq, ne, lt_s, le_s, gt_s, ge_s, lt_u, le_u, gt_u, ge_u}` |
| Unary op | `(<op> operand)` | `eqz`, `clz`, `ctz`, `popcnt`, `i32.wrap_i64`, `i64.extend_i32_s`, `i64.extend_i32_u`, `extend8_s`, `extend16_s`, `i64.extend32_s` |
| Trap | `(trap unreachable)` / `(trap out_of_fuel)` | Explicit runtime trap inside `WasmRes` |
| Ok | `(ok expr)` | Pure value lifted into `WasmRes` |
| Try-let | `(try-let (name ty) value body)` | Monadic bind (`wasm_bind value (fun name : ty => body)`) |
| Join-point continuation | `(let-cont (name ((p ty) ...) ret) fun_body body)` | Local continuation for structured `block`/`br`/`br_if`/`br_table` and live-out local mutations |
| Continuation jump | `(jump cont arg0 ...)` | Tail jump to a local continuation (distinct from `call` so `eff` is never threaded) |
| Fuel-bounded loop | `(let-fix (name fuel ((p ty) ...) (res ret)) loop_body body)` | Local `fix` loop returning `WasmRes` with `TrapOutOfFuel` on `fuel = O` |
| Loop jump | `(jump-loop name arg0 ...)` | Entry or back-edge into a local `let-fix` loop |
| Switch | `(switch (result ty) scrutinee (0 case0) ... (default def))` | Multi-way dispatch lowered from `br_table` |
| Conditional | `(if (result ty) cond then else)` | Branch taken when `cond != 0`; also used to lift `select` |
| Struct construct | `(struct.new Name f0 f1 ...)` | Fields in declaration order |
| Struct read | `(struct.get Name.field target)` | Named field projection |
| Internal call | `(call func arg0 arg1 ...)` | Threads `eff` automatically if callee has `uses_effects = true` |
| Effect call | `(effect-call name arg0 arg1 ...)` | Always bound to a fresh `let` so effect order is preserved |
| Unit | `()` | Unit literal |

## Effect Propagation Rule

1. During lifting, any function containing an `EffectCall` node is initially marked `uses_effects = true`.
2. After all functions are lifted, `propagate_effects` runs a fixed-point loop: if function `A` contains a `Call` to function `B` and `B.uses_effects == true`, then `A.uses_effects` is set to `true`.
3. When emitting to Lean 4 or Rocq/Coq:
   - If a module has at least one `EffectDecl`, an `Effects` structure/record is generated containing one function field per declared effect.
   - Pure functions (`uses_effects == false`) are emitted with no `eff` parameter.
   - Effectful functions (`uses_effects == true`) take `(eff : Effects)` as their first parameter and pass `eff` to every `EffectCall` and every call to an effectful internal function.

> **Note:** Effect calls are bound to fresh `let` names in evaluation order (`res_0`, `res_1`, ...), and void-returning effect calls are bound as `_eff_N : unit`. This keeps the IR in ANF form and prevents subexpression duplication.

## Lowering Table (IR → Lean 4 & Rocq/Coq)

| IR Construct | Lean 4 (`src/emit/lean.rs`) | Rocq / Coq (`src/emit/rocq.rs`) |
| --- | --- | --- |
| `i32` / `i64` | `WasmI32` / `WasmI64` (`abbrev := Int`) | `WasmI32` / `WasmI64` (`bv 32` / `bv 64` from `WasmBV.v`) |
| integer literal | `n` / `(-n)` | `(i32_of_Z n)` / `(i64_of_Z n)` |
| `bool` | `Bool` | `bool` |
| `unit` / `()` | `Unit` / `()` | `unit` / `tt` |
| `(struct S (f ty) ...)` | `structure S where f : ty` | `Record S := mk_S { f : ty; }.` |
| `(effect m/e (p...) ret)` | field `e : p -> ... -> ret` on `structure Effects` | field `e : p -> ... -> ret;` on `Record Effects` |
| `add` / `sub` / `mul` | `+` / `-` / `*` | `bv_add` / `bv_sub` / `bv_mul` |
| `div_s` / `div_u` / `rem_s` / `rem_u` | `Int.tdiv` / `Int.ediv` / `Int.tmod` / `Int.emod` | `bv_div_s` / `bv_div_u` / `bv_rem_s` / `bv_rem_u` (returning `WasmRes`) |
| `and` / `or` / `xor` | `wasmAnd` / `wasmOr` / `wasmXor` | `bv_and` / `bv_or` / `bv_xor` |
| `shl` / `shr_s` / `shr_u` / `rotl` / `rotr` | `wasmShl` / `wasmShrS` / `wasmShrU` / `wasmRotl` / `wasmRotr` | `bv_shl` / `bv_shr_s` / `bv_shr_u` / `bv_rotl` / `bv_rotr` |
| `clz` / `ctz` / `popcnt` | `wasmClz` / `wasmCtz` / `wasmPopcnt` | `bv_clz` / `bv_ctz` / `bv_popcnt` |
| `wrap_i64` / `extend_i32_s` / `extend_i32_u` | `wasmWrapI64` / `wasmExtendI32S` / `wasmExtendI32U` | `i32_wrap_i64` / `i64_extend_i32_s` / `i64_extend_i32_u` |
| `extend8_s` / `extend16_s` / `extend32_s` | `wasmExtend8S` / `wasmExtend16S` / `wasmExtend32S` | `i32_extend8_s` / `i32_extend16_s` / `i64_extend8_s` / `i64_extend16_s` / `i64_extend32_s` |
| `(trap unreachable)` / `(ok e)` / `(try-let ...)` | `Except.error Trap.unreachable` / `Except.ok e` / `let x <- v` | `(Err TrapUnreachable)` / `(Ok e)` / `(wasm_bind v (fun x : ty => b))` |
| `(let-cont (k ...) fb b)` / `(jump k ...)` | `let k ... := fb` (newline) `b` / `(k ...)` | `let k ... : Ret := fb in b` / `(k ...)` |
| `(let-fix (l f ...) lb b)` / `(jump-loop l ...)` | `let rec l (f : Nat) ... := lb` (newline) `b` / `(l ...)` | `let fix l (f_in : nat) ... {struct f_in} : WasmRes Ret := match f_in with \| O => (Err TrapOutOfFuel) \| S f => lb end in b` / `(l fuel ...)` |
| `(switch ... s (0 c0) ... (default d))` | `match s with \| 0 => c0 ...` | `(match bv_unsigned s with \| 0 => c0 ... \| _ => d end)` |
| `eq` / `ne` | `wasmBool (a == b)` / `wasmBool (a != b)` | `bv_eq` / `bv_ne` |
| `lt_s` / `le_s` / `gt_s` / `ge_s` | `wasmBool (a < b)` etc. | `bv_lt_s` / `bv_le_s` / `bv_gt_s` / `bv_ge_s` |
| `lt_u` / `le_u` / `gt_u` / `ge_u` | `wasmBool (a < b)` etc. (placeholder) | `bv_lt_u` / `bv_le_u` / `bv_gt_u` / `bv_ge_u` |
| `eqz` | `wasmBool (a == 0)` | `bv_eqz` |
| `(if ... c t e)` | `if wasmTruth c then t else e` | `(if wasm_truth c then t else e)` |
| `(let (x ty) v b)` | `let x : ty := v` (newline) `b` | `let x : ty := v in b` |
| `(struct.new S ...)` | `(S.mk ...)` | `(mk_S ...)` |
| `(struct.get S.f t)` | `(t).f` | `(f t)` |
| `(call f ...)` | `(f ...)` (or `(f eff ...)`) | `(f ...)` (or `(f eff ...)`) |
| `(effect-call e ...)` | `(eff.e ...)` | `(e eff ...)` |

## Identifier Sanitization

`sanitize_ident` in [src/ir.rs](../src/ir.rs) replaces characters outside `[A-Za-z0-9_]` with `_`, prefixes leading digits with `_`, and maps empty strings to `_unnamed`. Reserved keyword escaping and collision disambiguation are not yet implemented (see [README.md](../README.md#phase-3-richer-types--component-model-wit)).
