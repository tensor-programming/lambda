(* Formal verification proofs covering structured control flow
   (block, br, br_if, br_table, early return, live-out local mutation)
   and its interaction with the WasmRes trap monad.

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/control_flow.v
     rocq compile -Q rocq "" -Q target/out "" examples/control_flow_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/control_flow.v
     coqc -Q rocq "" -Q target/out "" examples/control_flow_proof.v *)

From Coq Require Import ZArith Bool Lia.
Require Import WasmBV control_flow.

Open Scope Z_scope.

Theorem guard_return_neg : forall x : WasmI32,
  bv_signed x < 0 ->
  guard_return x = i32_of_Z (-1).
Proof.
  intros x Hneg.
  unfold guard_return, bv_lt_s.
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; simpl; lia).
  rewrite wasm_truth_wasm_bool.
  assert (Hlt : (bv_signed x <? 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt; reflexivity.
Qed.

Theorem guard_return_zero :
  guard_return (i32_of_Z 0) = i32_of_Z 0.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem guard_return_pos : forall x : WasmI32,
  bv_signed x > 0 ->
  guard_return x = bv_mul x (i32_of_Z 2).
Proof.
  intros x Hpos.
  unfold guard_return, bv_lt_s, bv_eqz.
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; simpl; lia).
  rewrite !wasm_truth_wasm_bool.
  assert (Hlt : (bv_signed x <? 0) = false) by (apply Z.ltb_ge; lia).
  assert (Hnz : (bv_unsigned x =? 0) = false).
  { apply Z.eqb_neq; intro Hz; apply bv_signed_eq_0_iff in Hz; lia. }
  rewrite Hlt, Hnz; reflexivity.
Qed.

Theorem classify_0 : classify (i32_of_Z 0) = i32_of_Z 10.
Proof. apply bv_eq_iff; vm_compute; reflexivity. Qed.

Theorem classify_1 : classify (i32_of_Z 1) = i32_of_Z 20.
Proof. apply bv_eq_iff; vm_compute; reflexivity. Qed.

Theorem classify_2 : classify (i32_of_Z 2) = i32_of_Z 30.
Proof. apply bv_eq_iff; vm_compute; reflexivity. Qed.

Theorem classify_default : forall x : WasmI32,
  bv_unsigned x >= 3 ->
  classify x = i32_of_Z 99.
Proof.
  intros x Hge.
  unfold classify.
  destruct (bv_unsigned x) as [| p | p] eqn:Hu.
  - lia.
  - destruct p as [p | p |]; [reflexivity | | lia].
    destruct p; [reflexivity | reflexivity | lia].
  - pose proof (bv_unsigned_range x); lia.
Qed.

Theorem early_exit_zero : forall y : WasmI32,
  early_exit (i32_of_Z 0) y = i32_of_Z (-1).
Proof.
  intro y; unfold early_exit; reflexivity.
Qed.

Theorem early_exit_nonzero : forall (x y : WasmI32),
  bv_unsigned x <> 0 ->
  early_exit x y = bv_add x y.
Proof.
  intros x y Hnz.
  unfold early_exit, bv_eqz.
  rewrite wasm_truth_wasm_bool.
  assert (H : (bv_unsigned x =? 0) = false) by (apply Z.eqb_neq; exact Hnz).
  rewrite H; reflexivity.
Qed.

Theorem abs_plus_one_nonneg : forall x : WasmI32,
  bv_signed x >= 0 ->
  abs_plus_one x = bv_add x (i32_of_Z 1).
Proof.
  intros x Hnn.
  unfold abs_plus_one, bv_ge_s.
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; simpl; lia).
  rewrite wasm_truth_wasm_bool.
  assert (H : (bv_signed x >=? 0) = true) by (apply Z.geb_le; lia).
  rewrite H; reflexivity.
Qed.

Theorem abs_plus_one_neg : forall x : WasmI32,
  bv_signed x < 0 ->
  abs_plus_one x = bv_add (bv_sub (i32_of_Z 0) x) (i32_of_Z 1).
Proof.
  intros x Hneg.
  unfold abs_plus_one, bv_ge_s.
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; simpl; lia).
  rewrite wasm_truth_wasm_bool.
  assert (H : (bv_signed x >=? 0) = false).
  { destruct (bv_signed x >=? 0) eqn:E; [apply Z.geb_le in E; lia | reflexivity]. }
  rewrite H; reflexivity.
Qed.

Theorem branch_mut_local_zero :
  branch_mut_local (i32_of_Z 0) = i32_of_Z 42.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem branch_mut_local_nonzero : forall x : WasmI32,
  bv_unsigned x <> 0 ->
  branch_mut_local x = bv_add x (i32_of_Z 100).
Proof.
  intros x Hnz.
  unfold branch_mut_local, bv_eqz.
  rewrite wasm_truth_wasm_bool.
  assert (H : (bv_unsigned x =? 0) = false) by (apply Z.eqb_neq; exact Hnz).
  rewrite H; reflexivity.
Qed.

Theorem safe_div_early_return_never_traps : forall (a b : WasmI32),
  exists r : WasmI32, safe_div_early_return a b = Ok r.
Proof.
  intros a b.
  unfold safe_div_early_return, bv_eqz.
  rewrite wasm_truth_wasm_bool.
  destruct (Z.eqb_spec (bv_unsigned b) 0) as [Hz | Hnz].
  - eexists; reflexivity.
  - rewrite bv_div_u_ok by exact Hnz.
    eexists; reflexivity.
Qed.
