(* Formal verification proofs covering the WasmRes trap monad,
   rotates, bit counts, and integer conversions/extensions.

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/traps_and_conv.v
     rocq compile -Q rocq "" -Q target/out "" examples/traps_and_conv_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/traps_and_conv.v
     coqc -Q rocq "" -Q target/out "" examples/traps_and_conv_proof.v *)

From Coq Require Import ZArith Bool Lia.
Require Import WasmBV traps_and_conv.

Open Scope Z_scope.

Theorem safe_div_u_never_traps : forall (a b : WasmI32),
  exists r : WasmI32, safe_div_u a b = Ok r.
Proof.
  intros a b.
  unfold safe_div_u, bv_eqz.
  rewrite wasm_truth_wasm_bool.
  destruct (Z.eqb_spec (bv_unsigned b) 0) as [Hz | Hnz].
  - eexists; reflexivity.
  - rewrite bv_div_u_ok by exact Hnz.
    eexists; reflexivity.
Qed.

Theorem checked_div_s_by_zero : forall (a : WasmI32),
  checked_div_s a (i32_of_Z 0) = Err TrapDivByZero.
Proof.
  intro a; unfold checked_div_s.
  apply bv_div_s_zero.
  reflexivity.
Qed.

Theorem checked_div_s_overflow :
  checked_div_s (i32_of_Z (-2147483648)) (i32_of_Z (-1)) = Err TrapIntOverflow.
Proof.
  unfold checked_div_s.
  apply bv_div_s_overflow.
  - apply bv_signed_of_Z_in_range; unfold half_modulus; simpl; lia.
  - apply bv_signed_of_Z_in_range; unfold half_modulus; simpl; lia.
Qed.

Theorem checked_rem_s_min_neg_one_no_trap :
  checked_rem_s (i32_of_Z (-2147483648)) (i32_of_Z (-1)) = Ok (i32_of_Z 0).
Proof.
  unfold checked_rem_s.
  rewrite bv_rem_s_ok by discriminate.
  apply (f_equal Ok); apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem div_plus_one_propagates_trap : forall (a : WasmI32),
  div_plus_one a (i32_of_Z 0) = Err TrapDivByZero.
Proof.
  intro a; unfold div_plus_one.
  rewrite bv_div_s_zero by reflexivity.
  reflexivity.
Qed.

Theorem div_plus_one_ok :
  div_plus_one (i32_of_Z 6) (i32_of_Z 2) = Ok (i32_of_Z 4).
Proof.
  unfold div_plus_one.
  rewrite bv_div_s_ok by (try (vm_compute; discriminate); intros [_ H]; vm_compute in H; discriminate).
  simpl wasm_bind.
  apply (f_equal Ok); apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem rotl_wraps_msb_to_lsb :
  rotl_i32 (i32_of_Z (-2147483648)) (i32_of_Z 1) = i32_of_Z 1.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem rotr_wraps_lsb_to_msb :
  rotr_i32 (i32_of_Z 1) (i32_of_Z 1) = i32_of_Z (-2147483648).
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem clz_of_one_is_31 :
  clz_i32 (i32_of_Z 1) = i32_of_Z 31.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem ctz_of_eight_is_3 :
  ctz_i32 (i32_of_Z 8) = i32_of_Z 3.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem popcnt_of_0xff_is_8 :
  popcnt_i32 (i32_of_Z 255) = i32_of_Z 8.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem sign_ext8_of_0xff_is_neg_one :
  sign_ext8 (i32_of_Z 255) = i32_of_Z (-1).
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem roundtrip_s_identity : forall x : WasmI32,
  roundtrip_s x = x.
Proof.
  intro x; unfold roundtrip_s; apply i32_wrap_i64_extend_s.
Qed.

Theorem roundtrip_u_identity : forall x : WasmI32,
  roundtrip_u x = x.
Proof.
  intro x; unfold roundtrip_u; apply i32_wrap_i64_extend_u.
Qed.

Theorem require_nonneg_traps_on_neg : forall x : WasmI32,
  bv_signed x < 0 ->
  require_nonneg x = Err TrapUnreachable.
Proof.
  intros x Hneg.
  unfold require_nonneg, bv_lt_s.
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; simpl; lia).
  rewrite wasm_truth_wasm_bool.
  assert (Hlt : (bv_signed x <? 0) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt; reflexivity.
Qed.

Theorem require_nonneg_ok : forall x : WasmI32,
  bv_signed x >= 0 ->
  require_nonneg x = Ok x.
Proof.
  intros x Hnn.
  unfold require_nonneg, bv_lt_s.
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; simpl; lia).
  rewrite wasm_truth_wasm_bool.
  assert (Hlt : (bv_signed x <? 0) = false) by (apply Z.ltb_ge; lia).
  rewrite Hlt; reflexivity.
Qed.
