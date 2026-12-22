(* Formal verification proofs over the transpiled `bank` module
   using exact fixed-width 32-bit and 64-bit WebAssembly bitvectors (`WasmBV`).

   Rocq 9:
     rocq compile -Q rocq "" -Q target/out "" rocq/WasmBV.v
     rocq compile -Q rocq "" -Q target/out "" target/out/bank.v
     rocq compile -Q rocq "" -Q target/out "" examples/bank_proof.v

   Coq 8.20:
     coqc -Q rocq "" -Q target/out "" rocq/WasmBV.v
     coqc -Q rocq "" -Q target/out "" target/out/bank.v
     coqc -Q rocq "" -Q target/out "" examples/bank_proof.v *)

From Coq Require Import ZArith Bool Lia.
Require Import WasmBV bank.

Open Scope Z_scope.

Theorem can_withdraw_spec : forall (acct : Account) (amt : WasmI64),
  can_withdraw acct amt = i32_of_Z 1 <->
    bv_unsigned (active acct) <> 0 /\
    bv_signed amt > 0 /\
    bv_signed (balance acct) >= bv_signed amt.
Proof.
  intros acct amt.
  unfold can_withdraw, bv_ne, bv_gt_s, bv_ge_s.
  rewrite !bv_and_wasm_bool.
  change (i32_of_Z 0) with (bv_of_Z 32%positive 0).
  rewrite bv_unsigned_of_Z_in_range by (unfold modulus; lia).
  rewrite bv_signed_of_Z_in_range by (unfold half_modulus; lia).
  rewrite wasm_bool_eq_one, !andb_true_iff.
  rewrite negb_true_iff, Z.eqb_neq, Z.gtb_ltb, Z.ltb_lt, Z.geb_leb, Z.leb_le.
  lia.
Qed.

Theorem withdraw_inactive_fails : forall (eff : Effects) (id : WasmI64) (amt : WasmI64),
  bv_unsigned (active (load_account eff id)) = 0 ->
  withdraw eff id amt = i64_of_Z (-1).
Proof.
  intros eff id amt Hinactive.
  unfold withdraw, can_withdraw, bv_ne, bv_gt_s, bv_ge_s.
  cbn beta.
  rewrite Hinactive.
  simpl (Z.eqb 0 (bv_unsigned (i32_of_Z 0))).
  rewrite !bv_and_wasm_bool.
  simpl (negb true && _)%bool.
  rewrite wasm_truth_wasm_bool.
  reflexivity.
Qed.

Theorem withdraw_nonnegative_when_allowed :
  forall (eff : Effects) (id : WasmI64) (amt : WasmI64),
  can_withdraw (load_account eff id) amt = i32_of_Z 1 ->
  bv_signed (withdraw eff id amt) >= 0.
Proof.
  intros eff id amt Hallowed.
  assert (Hspec := Hallowed).
  apply can_withdraw_spec in Hspec as [_ [Hpos Hbal]].
  unfold withdraw.
  cbn beta.
  assert (Htruth : wasm_truth (can_withdraw (load_account eff id) amt) = true).
  { apply wasm_truth_true. rewrite Hallowed. discriminate. }
  rewrite Htruth.
  pose proof (bv_signed_range (balance (load_account eff id))) as Hbal_rng.
  pose proof (bv_signed_range amt) as Hamt_rng.
  rewrite bv_sub_signed_no_overflow by lia.
  lia.
Qed.
