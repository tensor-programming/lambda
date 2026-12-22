(* Formal proofs exercising exact 32-bit WebAssembly bitvector semantics.

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/bv_ops.v
     rocq compile -Q rocq "" -Q target/out "" examples/bv_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/bv_ops.v
     coqc -Q rocq "" -Q target/out "" examples/bv_proof.v *)

From Coq Require Import ZArith.
Require Import WasmBV bv_ops.

Open Scope Z_scope.

Theorem i32_int_max_wraps_to_int_min :
  wrap_add_i32 (i32_of_Z 2147483647) (i32_of_Z 1) = i32_of_Z (-2147483648).
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem i32_neg_one_plus_one_is_zero :
  wrap_add_i32 (i32_of_Z (-1)) (i32_of_Z 1) = i32_of_Z 0.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem unsigned_lt_neg_one_is_max :
  is_lt_unsigned (i32_of_Z 0) (i32_of_Z (-1)) = i32_of_Z 1.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem shr_s_preserves_sign_of_neg_one :
  arith_shr (i32_of_Z (-1)) (i32_of_Z 1) = i32_of_Z (-1).
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.

Theorem shr_u_clears_sign_bit :
  logic_shr (i32_of_Z (-1)) (i32_of_Z 1) = i32_of_Z 2147483647.
Proof.
  apply bv_eq_iff; vm_compute; reflexivity.
Qed.
