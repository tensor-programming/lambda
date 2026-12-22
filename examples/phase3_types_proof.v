(* Formal verification proofs over Phase 3 features:
   - Immutable WasmGC arrays (`array.new`, `array.new_fixed`, `array.get`, `array.len`)
   - Recursive type groups (`Inductive Node`) and nullable references (`option Node`)
   - 1-level empty-base subtype hierarchies (`Inductive Shape`), `ref.test`, `ref.cast`, `br_on_cast`
   - Reserved keyword escaping (`w_match`, `w_end`) and collision disambiguation (`foo_bar`, `foo_bar_1`)

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/phase3_types.v
     rocq compile -Q rocq "" -Q target/out "" examples/phase3_types_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/phase3_types.v
     coqc -Q rocq "" -Q target/out "" examples/phase3_types_proof.v *)

From Coq Require Import ZArith Bool List Lia.
Require Import WasmBV phase3_types.

Open Scope Z_scope.

Theorem make_arr_len_eq : forall (init len : WasmI32),
  make_arr_len init len = len.
Proof.
  intros init len.
  unfold make_arr_len.
  apply wasm_array_len_new.
Qed.

Theorem fixed_arr_get_0 : forall a b c : WasmI32,
  fixed_arr_get a b c (i32_of_Z 0) = Ok a.
Proof.
  intros a b c.
  unfold fixed_arr_get, wasm_array_get.
  simpl.
  reflexivity.
Qed.

Theorem fixed_arr_get_2 : forall a b c : WasmI32,
  fixed_arr_get a b c (i32_of_Z 2) = Ok c.
Proof.
  intros a b c.
  unfold fixed_arr_get, wasm_array_get.
  simpl.
  reflexivity.
Qed.

Theorem fixed_arr_get_oob_3 : forall a b c : WasmI32,
  fixed_arr_get a b c (i32_of_Z 3) = Err TrapOutOfBounds.
Proof.
  intros a b c.
  unfold fixed_arr_get, wasm_array_get.
  simpl.
  reflexivity.
Qed.

Theorem sum_array_example :
  sum_array 10%nat (i32_of_Z 7) (i32_of_Z 4) = Ok (i32_of_Z 28).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem list_sum_none : forall fuel : nat,
  list_sum (S fuel) None = Ok (i32_of_Z 0).
Proof.
  intro fuel.
  simpl.
  reflexivity.
Qed.

Theorem make_two_list_sum_spec : forall a b : WasmI32,
  make_two_list_sum 5%nat a b = Ok (bv_add a b).
Proof.
  intros a b.
  unfold make_two_list_sum, make_two_list.
  simpl.
  unfold wasm_bind.
  change (i32_of_Z 0) with (bv_of_Z 32%positive 0).
  rewrite bv_add_0_r.
  reflexivity.
Qed.

Theorem is_circle_circle : forall r : WasmI32,
  is_circle (Shape_Circle (mk_Circle r)) = i32_of_Z 1.
Proof.
  intro r; reflexivity.
Qed.

Theorem is_circle_rect : forall w h : WasmI32,
  is_circle (Shape_Rect (mk_Rect w h)) = i32_of_Z 0.
Proof.
  intros w h; reflexivity.
Qed.

Theorem circle_radius_circle : forall r : WasmI32,
  circle_radius (Shape_Circle (mk_Circle r)) = Ok r.
Proof.
  intro r; reflexivity.
Qed.

Theorem circle_radius_rect_traps : forall w h : WasmI32,
  circle_radius (Shape_Rect (mk_Rect w h)) = Err TrapCastFailure.
Proof.
  intros w h; reflexivity.
Qed.

Theorem shape_score_circle : forall r : WasmI32,
  shape_score (Shape_Circle (mk_Circle r)) = r.
Proof.
  intro r; reflexivity.
Qed.

Theorem shape_score_rect : forall w h : WasmI32,
  shape_score (Shape_Rect (mk_Rect w h)) = bv_mul w h.
Proof.
  intros w h; reflexivity.
Qed.

Theorem keyword_collision_computes :
  keyword_collision (i32_of_Z 1) (i32_of_Z 2) (i32_of_Z 4) (i32_of_Z 8) = i32_of_Z 15.
Proof.
  vm_compute.
  reflexivity.
Qed.
