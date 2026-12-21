(* Formal verification proofs over the transpiled `bank` module.
   Run with:
     coqc -Q target/out "" target/out/bank.v
     coqc -Q target/out "" examples/bank_proof.v *)

From Coq Require Import ZArith Bool Lia.
Require Import bank.

Open Scope Z_scope.

Lemma land_wasm_bool : forall b1 b2 : bool,
  Z.land (wasm_bool b1) (wasm_bool b2) = wasm_bool (b1 && b2).
Proof.
  intros [] []; reflexivity.
Qed.

Lemma wasm_bool_eq_1 : forall b : bool,
  wasm_bool b = 1 <-> b = true.
Proof.
  intros []; simpl; split; intro H; try discriminate; reflexivity.
Qed.

Lemma wasm_truth_1 : forall v : WasmI32,
  wasm_truth v = true <-> v <> 0.
Proof.
  intro v; unfold wasm_truth.
  rewrite negb_true_iff, Z.eqb_neq.
  tauto.
Qed.

Theorem can_withdraw_spec : forall (acct : Account) (amt : WasmI64),
  can_withdraw acct amt = 1 <->
    active acct <> 0 /\ amt > 0 /\ balance acct >= amt.
Proof.
  intros acct amt.
  unfold can_withdraw.
  rewrite !land_wasm_bool, wasm_bool_eq_1, !andb_true_iff.
  rewrite negb_true_iff, Z.eqb_neq, Z.gtb_ltb, Z.ltb_lt, Z.geb_leb, Z.leb_le.
  lia.
Qed.

Theorem withdraw_inactive_fails : forall (eff : Effects) (id : WasmI64) (amt : WasmI64),
  active (load_account eff id) = 0 ->
  withdraw eff id amt = -1.
Proof.
  intros eff id amt Hinactive.
  unfold withdraw, can_withdraw.
  cbn beta.
  rewrite Hinactive.
  simpl.
  reflexivity.
Qed.

Theorem withdraw_nonnegative_when_allowed :
  forall (eff : Effects) (id : WasmI64) (amt : WasmI64),
  can_withdraw (load_account eff id) amt = 1 ->
  withdraw eff id amt >= 0.
Proof.
  intros eff id amt Hallowed.
  assert (Hspec := Hallowed).
  apply can_withdraw_spec in Hspec as [_ [Hpos Hbal]].
  unfold withdraw.
  cbn beta.
  assert (Htruth : wasm_truth (can_withdraw (load_account eff id) amt) = true).
  { apply wasm_truth_1. rewrite Hallowed. discriminate. }
  rewrite Htruth.
  lia.
Qed.
