(* Formal verification proofs over the Component Model (WIT) `domain` interface.
   Demonstrates idiomatic Rocq/Coq ADTs (`string`, `option`, `list`, `WitResult`,
   `Record`, and `Inductive` enums/variants) lifted from `examples/domain.wit`.

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/domain.v
     rocq compile -Q rocq "" -Q target/out "" examples/domain_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/domain.v
     coqc -Q rocq "" -Q target/out "" examples/domain_proof.v *)

From Coq Require Import ZArith Bool List String Lia.
Require Import WasmBV domain.

Open Scope Z_scope.
Open Scope string_scope.

Definition mock_ledger : Effects :=
  mk_Effects
    (fun acct_id =>
      if Z.eqb (bv_unsigned acct_id) 1 then
        Some (mk_account_info (i64_of_Z 1) "Alice" (i64_of_Z 500) account_status_active)
      else if Z.eqb (bv_unsigned acct_id) 2 then
        Some (mk_account_info (i64_of_Z 2) "Bob" (i64_of_Z 100) account_status_frozen)
      else
        None)
    (fun acct_id amt _tags =>
      if Z.leb (bv_signed amt) 0 then
        WitErr tx_error_invalid_amount
      else if Z.eqb (bv_unsigned acct_id) 2 then
        WitErr tx_error_account_frozen
      else if Z.ltb 500 (bv_signed amt) then
        WitErr (tx_error_insufficient_funds (i64_of_Z 500))
      else
        WitOk (i64_of_Z (500 - bv_signed amt))).

Theorem mock_find_alice :
  find_account mock_ledger (i64_of_Z 1) =
    Some (mk_account_info (i64_of_Z 1) "Alice" (i64_of_Z 500) account_status_active).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem mock_find_missing :
  find_account mock_ledger (i64_of_Z 99) = None.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem mock_debit_ok :
  apply_debit mock_ledger (i64_of_Z 1) (i64_of_Z 200) (cons (i32_of_Z 1) nil) =
    WitOk (i64_of_Z 300).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem mock_debit_frozen :
  apply_debit mock_ledger (i64_of_Z 2) (i64_of_Z 50) nil =
    WitErr tx_error_account_frozen.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem mock_debit_insufficient :
  apply_debit mock_ledger (i64_of_Z 1) (i64_of_Z 900) nil =
    WitErr (tx_error_insufficient_funds (i64_of_Z 500)).
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem mock_debit_invalid_amount :
  apply_debit mock_ledger (i64_of_Z 1) (i64_of_Z 0) nil =
    WitErr tx_error_invalid_amount.
Proof.
  vm_compute.
  reflexivity.
Qed.

Theorem account_status_exhaustive : forall s : account_status,
  s = account_status_active \/ s = account_status_frozen \/ s = account_status_closed.
Proof.
  intro s.
  destruct s; auto.
Qed.
