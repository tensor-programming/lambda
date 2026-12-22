(* Formal verification proofs covering fuel-bounded loops, nested loops,
   direct recursion, mutual recursion, and TrapOutOfFuel.

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/loops.v
     rocq compile -Q rocq "" -Q target/out "" examples/loops_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/loops.v
     coqc -Q rocq "" -Q target/out "" examples/loops_proof.v *)

From Coq Require Import ZArith Bool Lia.
Require Import WasmBV loops.

Open Scope Z_scope.

Theorem sum_to_n_5 :
  sum_to_n 20%nat (i32_of_Z 5) = Ok (i32_of_Z 15).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem sum_to_n_out_of_fuel :
  sum_to_n 3%nat (i32_of_Z 10) = Err TrapOutOfFuel.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem sum_to_n_zero_fuel : forall n : WasmI32,
  sum_to_n 0%nat n = Err TrapOutOfFuel.
Proof.
  intro n; reflexivity.
Qed.

Theorem first_ge_ten_from_1 :
  first_ge_ten 10%nat (i32_of_Z 1) = Ok (i32_of_Z 10).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem first_ge_ten_from_15 :
  first_ge_ten 5%nat (i32_of_Z 15) = Ok (i32_of_Z 15).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem nested_mul_3_4 :
  nested_mul 50%nat (i32_of_Z 3) (i32_of_Z 4) = Ok (i32_of_Z 12).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem fact_5 :
  fact 10%nat (i32_of_Z 5) = Ok (i32_of_Z 120).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem fact_out_of_fuel :
  fact 2%nat (i32_of_Z 5) = Err TrapOutOfFuel.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem fact_plus_one_5 :
  fact_plus_one 10%nat (i32_of_Z 5) = Ok (i32_of_Z 121).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem is_even_6 :
  is_even 10%nat (i32_of_Z 6) = Ok (i32_of_Z 1).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem is_even_5 :
  is_even 10%nat (i32_of_Z 5) = Ok (i32_of_Z 0).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem is_odd_7 :
  is_odd 10%nat (i32_of_Z 7) = Ok (i32_of_Z 1).
Proof.
  vm_compute.
  reflexivity.
Qed.
