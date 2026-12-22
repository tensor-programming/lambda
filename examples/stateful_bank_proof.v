(* Formal verification proofs over `stateful_bank` using the `StateM` / `StateResM`
   monads and `EffectsContract` specifications.

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/stateful_bank.v
     rocq compile -Q rocq "" -Q target/out "" examples/stateful_bank_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/stateful_bank.v
     coqc -Q rocq "" -Q target/out "" examples/stateful_bank_proof.v *)

From Coq Require Import ZArith Bool Lia.
Require Import WasmBV stateful_bank.

Open Scope Z_scope.

(* Concrete stateful ledger mock where the state is the current Account. *)
Definition ledger_eff : Effects Account :=
  mk_Effects
    (fun _id s => (s, s))
    (fun _id new_bal s => (i32_of_Z 1, mk_Account new_bal (active s))).

(* Two consecutive withdrawals: 500 -> 300 -> 50. *)
Theorem double_withdraw_updates_state :
  double_withdraw ledger_eff (i64_of_Z 1) (i64_of_Z 200) (i64_of_Z 250)
    (mk_Account (i64_of_Z 500) (i32_of_Z 1))
  = (i64_of_Z 50, mk_Account (i64_of_Z 50) (i32_of_Z 1)).
Proof.
  vm_compute.
  reflexivity.
Qed.

(* Second withdrawal observes the reduced balance (200) written by the first,
   so withdrawing 300 twice rejects the second call while keeping balance = 200. *)
Theorem double_withdraw_second_sees_reduced_balance :
  double_withdraw ledger_eff (i64_of_Z 1) (i64_of_Z 300) (i64_of_Z 300)
    (mk_Account (i64_of_Z 500) (i32_of_Z 1))
  = (i64_of_Z (-1), mk_Account (i64_of_Z 200) (i32_of_Z 1)).
Proof.
  vm_compute.
  reflexivity.
Qed.

(* Trapping before any effect runs preserves arbitrary state `s` for any `eff`. *)
Theorem withdraw_split_div_by_zero_preserves_state :
  forall (S : Type) (eff : Effects S) (id total : WasmI64) (s : S),
  withdraw_split eff id total (i64_of_Z 0) s = (Err TrapDivByZero, s).
Proof.
  intros S eff id total s.
  unfold withdraw_split, state_res_bind, state_res_lift_res.
  rewrite bv_div_s_zero by reflexivity.
  reflexivity.
Qed.

(* Contract-driven proof (no concrete mock): for ANY state type `S` and ANY
   implementation `eff` satisfying `EffectsContract S eff`, a non-positive
   withdrawal amount is rejected and leaves the external state untouched. *)
Theorem withdraw_nonpositive_preserves_state_from_contract :
  forall (S : Type) (eff : Effects S) (Hcontract : EffectsContract S eff)
         (id amt : WasmI64) (s : S),
  bv_unsigned id <> 0 ->
  bv_signed amt <= 0 ->
  withdraw_once eff id amt s = (i64_of_Z (-1), s).
Proof.
  intros S eff Hcontract id amt s Hid Hnonpos.
  pose proof (load_account_spec S eff Hcontract id s Hid) as Hload.
  unfold withdraw_once, state_bind, state_ret.
  destruct (load_account eff id s) as [acct s'] eqn:Eload.
  destruct Hload as [Hs_eq _].
  subst s'.
  assert (Hfalse : wasm_truth (can_withdraw acct amt) = false).
  { unfold can_withdraw, bv_gt_s, bv_ne, bv_ge_s.
    rewrite !bv_and_wasm_bool, wasm_truth_wasm_bool.
    change (i64_of_Z 0) with (bv_of_Z 64%positive 0).
    rewrite bv_signed_of_Z_in_range by (unfold half_modulus; lia).
    assert (Hgt : (bv_signed amt >? 0) = false).
    { rewrite Z.gtb_ltb; apply Z.ltb_ge; lia. }
    rewrite Hgt, Bool.andb_false_l, Bool.andb_false_r.
    reflexivity. }
  rewrite Hfalse.
  reflexivity.
Qed.
