(* Self-contained, axiom-free fixed-width WebAssembly bitvector library for Rocq/Coq.
   Models Wasm i32 and i64 values with exact two's-complement wrapping semantics
   over modular integers in [0, 2^w) and explicit trap propagation via WasmRes. *)

From Coq Require Import ZArith Bool Lia Eqdep_dec List String.
Open Scope Z_scope.

Definition modulus (w : positive) : Z := 2 ^ (Z.pos w).
Definition half_modulus (w : positive) : Z := 2 ^ (Z.pos w - 1).

Lemma modulus_pos : forall w : positive, 0 < modulus w.
Proof.
  intro w; unfold modulus.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma half_modulus_pos : forall w : positive, 0 < half_modulus w.
Proof.
  intro w; unfold half_modulus.
  apply Z.pow_pos_nonneg; lia.
Qed.

Lemma modulus_eq_2_half : forall w : positive, modulus w = 2 * half_modulus w.
Proof.
  intro w; unfold modulus, half_modulus.
  replace (Z.pos w) with (1 + (Z.pos w - 1)) at 1 by lia.
  rewrite Z.pow_add_r by lia.
  reflexivity.
Qed.

Lemma bv_mod_wf : forall (w : positive) (x : Z),
  ((0 <=? x mod modulus w) && (x mod modulus w <? modulus w))%bool = true.
Proof.
  intros w x.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt.
  apply Z.mod_pos_bound.
  apply modulus_pos.
Qed.

Record bv (w : positive) : Type := mk_bv {
  bv_unsigned : Z;
  bv_wf : ((0 <=? bv_unsigned) && (bv_unsigned <? modulus w))%bool = true;
}.

Arguments mk_bv {w} _ _.
Arguments bv_unsigned {w} _.
Arguments bv_wf {w} _.

Lemma bv_eq_iff : forall {w : positive} (x y : bv w),
  x = y <-> bv_unsigned x = bv_unsigned y.
Proof.
  intros w [ux wx] [uy wy]; simpl; split.
  - intros H; inversion H; reflexivity.
  - intros H; subst uy.
    f_equal.
    apply UIP_dec.
    exact bool_dec.
Qed.

Lemma bv_unsigned_range : forall {w : positive} (x : bv w),
  0 <= bv_unsigned x < modulus w.
Proof.
  intros w x.
  pose proof (bv_wf x) as H.
  rewrite andb_true_iff, Z.leb_le, Z.ltb_lt in H.
  exact H.
Qed.

Definition bv_of_Z (w : positive) (x : Z) : bv w :=
  mk_bv (x mod modulus w) (bv_mod_wf w x).

Definition bv_signed {w : positive} (x : bv w) : Z :=
  if bv_unsigned x <? half_modulus w then bv_unsigned x else bv_unsigned x - modulus w.

Lemma bv_unsigned_of_Z : forall (w : positive) (x : Z),
  bv_unsigned (bv_of_Z w x) = x mod modulus w.
Proof.
  reflexivity.
Qed.

Lemma bv_unsigned_of_Z_in_range : forall (w : positive) (x : Z),
  0 <= x < modulus w ->
  bv_unsigned (bv_of_Z w x) = x.
Proof.
  intros w x Hrange.
  unfold bv_of_Z; simpl.
  apply Z.mod_small.
  exact Hrange.
Qed.

Lemma bv_signed_range : forall {w : positive} (x : bv w),
  -half_modulus w <= bv_signed x < half_modulus w.
Proof.
  intros w x.
  unfold bv_signed.
  pose proof (bv_unsigned_range x) as Hr.
  pose proof (modulus_eq_2_half w) as Hm.
  destruct (bv_unsigned x <? half_modulus w) eqn:Hlt.
  - apply Z.ltb_lt in Hlt; lia.
  - apply Z.ltb_ge in Hlt; lia.
Qed.

Lemma bv_signed_mod_eq : forall {w : positive} (x : bv w),
  bv_signed x mod modulus w = bv_unsigned x.
Proof.
  intros w x.
  unfold bv_signed.
  pose proof (bv_unsigned_range x) as Hr.
  pose proof (modulus_pos w) as Hpos.
  destruct (bv_unsigned x <? half_modulus w) eqn:Hlt.
  - apply Z.mod_small; exact Hr.
  - replace (bv_unsigned x - modulus w) with (bv_unsigned x + (-1) * modulus w) by ring.
    rewrite Z.mod_add by lia.
    apply Z.mod_small; exact Hr.
Qed.

Lemma bv_signed_of_Z_in_range : forall (w : positive) (x : Z),
  -half_modulus w <= x < half_modulus w ->
  bv_signed (bv_of_Z w x) = x.
Proof.
  intros w x Hrange.
  unfold bv_signed, bv_of_Z; simpl.
  pose proof (modulus_eq_2_half w) as Hm.
  pose proof (modulus_pos w) as Hpos.
  destruct (Z_lt_dec x 0) as [Hneg | Hnn].
  - assert (Hmod : x mod modulus w = x + modulus w).
    { replace x with ((x + modulus w) + (-1) * modulus w) at 1 by ring.
      rewrite Z.mod_add by lia.
      apply Z.mod_small; lia. }
    rewrite Hmod.
    assert (Hge : (x + modulus w <? half_modulus w) = false).
    { apply Z.ltb_ge; lia. }
    rewrite Hge; lia.
  - rewrite Z.mod_small by lia.
    assert (Hlt : (x <? half_modulus w) = true).
    { apply Z.ltb_lt; lia. }
    rewrite Hlt; reflexivity.
Qed.

Lemma bv_signed_eq_iff : forall {w : positive} (x y : bv w),
  x = y <-> bv_signed x = bv_signed y.
Proof.
  intros w x y; split.
  - intros H; subst y; reflexivity.
  - intros H.
    apply bv_eq_iff.
    rewrite <- (bv_signed_mod_eq x), <- (bv_signed_mod_eq y).
    rewrite H; reflexivity.
Qed.

Lemma bv_signed_eq_0_iff : forall {w : positive} (x : bv w),
  bv_signed x = 0 <-> bv_unsigned x = 0.
Proof.
  intros w x; split.
  - intros H.
    rewrite <- (bv_signed_mod_eq x), H, Z.mod_0_l.
    + reflexivity.
    + pose proof (modulus_pos w); lia.
  - intros H.
    unfold bv_signed.
    rewrite H.
    assert (Hlt : (0 <? half_modulus w) = true).
    { apply Z.ltb_lt; apply half_modulus_pos. }
    rewrite Hlt; reflexivity.
Qed.

(* Concrete WebAssembly integer types *)
Definition WasmI32 : Type := bv 32%positive.
Definition WasmI64 : Type := bv 64%positive.

Definition i32_of_Z (x : Z) : WasmI32 := bv_of_Z 32%positive x.
Definition i64_of_Z (x : Z) : WasmI64 := bv_of_Z 64%positive x.

Definition wasm_bool (b : bool) : WasmI32 := if b then i32_of_Z 1 else i32_of_Z 0.
Definition wasm_truth (v : WasmI32) : bool := negb (Z.eqb (bv_unsigned v) 0).

(* Trap monad for partial WebAssembly operations *)
Inductive Trap : Type :=
  | TrapDivByZero
  | TrapIntOverflow
  | TrapUnreachable
  | TrapOutOfFuel
  | TrapOutOfBounds
  | TrapNullRef
  | TrapCastFailure.

(* Component Model (WIT) result type — distinct from the WasmRes trap monad. *)
Inductive WitResult (A E : Type) : Type :=
  | WitOk (v : A)
  | WitErr (e : E).

Arguments WitOk {A E} _.
Arguments WitErr {A E} _.

Inductive WasmRes (A : Type) : Type :=
  | Ok (v : A)
  | Err (t : Trap).

Arguments Ok {A} _.
Arguments Err {A} _.

Definition wasm_bind {A B : Type} (m : WasmRes A) (k : A -> WasmRes B) : WasmRes B :=
  match m with
  | Ok v => k v
  | Err t => Err t
  end.

(* Arithmetic operations *)
Definition bv_add {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (bv_unsigned a + bv_unsigned b).

Definition bv_sub {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (bv_unsigned a - bv_unsigned b).

Definition bv_mul {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (bv_unsigned a * bv_unsigned b).

Definition bv_div_s {w : positive} (a b : bv w) : WasmRes (bv w) :=
  if bv_unsigned b =? 0 then Err TrapDivByZero
  else if (bv_signed a =? -half_modulus w) && (bv_signed b =? -1) then Err TrapIntOverflow
  else Ok (bv_of_Z w (Z.quot (bv_signed a) (bv_signed b))).

Definition bv_rem_s {w : positive} (a b : bv w) : WasmRes (bv w) :=
  if bv_unsigned b =? 0 then Err TrapDivByZero
  else Ok (bv_of_Z w (Z.rem (bv_signed a) (bv_signed b))).

Definition bv_div_u {w : positive} (a b : bv w) : WasmRes (bv w) :=
  if bv_unsigned b =? 0 then Err TrapDivByZero
  else Ok (bv_of_Z w (Z.div (bv_unsigned a) (bv_unsigned b))).

Definition bv_rem_u {w : positive} (a b : bv w) : WasmRes (bv w) :=
  if bv_unsigned b =? 0 then Err TrapDivByZero
  else Ok (bv_of_Z w (Z.modulo (bv_unsigned a) (bv_unsigned b))).

(* Bitwise operations *)
Definition bv_and {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.land (bv_unsigned a) (bv_unsigned b)).

Definition bv_or {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.lor (bv_unsigned a) (bv_unsigned b)).

Definition bv_xor {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.lxor (bv_unsigned a) (bv_unsigned b)).

(* Shift and rotate operations (count reduced modulo bit width per Wasm spec) *)
Definition bv_shl {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.shiftl (bv_unsigned a) (bv_unsigned b mod Z.pos w)).

Definition bv_shr_u {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.shiftr (bv_unsigned a) (bv_unsigned b mod Z.pos w)).

Definition bv_shr_s {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.shiftr (bv_signed a) (bv_unsigned b mod Z.pos w)).

Definition bv_rotl {w : positive} (a b : bv w) : bv w :=
  let k := bv_unsigned b mod Z.pos w in
  bv_of_Z w (Z.lor (Z.shiftl (bv_unsigned a) k)
                   (Z.shiftr (bv_unsigned a) (Z.pos w - k))).

Definition bv_rotr {w : positive} (a b : bv w) : bv w :=
  let k := bv_unsigned b mod Z.pos w in
  bv_of_Z w (Z.lor (Z.shiftr (bv_unsigned a) k)
                   (Z.shiftl (bv_unsigned a) (Z.pos w - k))).

(* Structural-recursion bit counts *)
Fixpoint clz_aux (n : nat) (x : Z) : Z :=
  match n with
  | O => 0
  | S n' =>
    if Z.testbit x (Z.of_nat n') then 0
    else 1 + clz_aux n' x
  end.

Definition bv_clz {w : positive} (a : bv w) : bv w :=
  bv_of_Z w (clz_aux (Pos.to_nat w) (bv_unsigned a)).

Fixpoint ctz_aux (n : nat) (i : Z) (x : Z) : Z :=
  match n with
  | O => 0
  | S n' =>
    if Z.testbit x i then 0
    else 1 + ctz_aux n' (i + 1) x
  end.

Definition bv_ctz {w : positive} (a : bv w) : bv w :=
  bv_of_Z w (ctz_aux (Pos.to_nat w) 0 (bv_unsigned a)).

Fixpoint popcnt_aux (n : nat) (i : Z) (x : Z) : Z :=
  match n with
  | O => 0
  | S n' =>
    (if Z.testbit x i then 1 else 0) + popcnt_aux n' (i + 1) x
  end.

Definition bv_popcnt {w : positive} (a : bv w) : bv w :=
  bv_of_Z w (popcnt_aux (Pos.to_nat w) 0 (bv_unsigned a)).

(* Integer conversions and sign extensions *)
Definition i32_wrap_i64 (x : WasmI64) : WasmI32 :=
  i32_of_Z (bv_unsigned x).

Definition i64_extend_i32_s (x : WasmI32) : WasmI64 :=
  i64_of_Z (bv_signed x).

Definition i64_extend_i32_u (x : WasmI32) : WasmI64 :=
  i64_of_Z (bv_unsigned x).

Definition bv_sign_extend {w : positive} (src_w : positive) (x : bv w) : bv w :=
  bv_of_Z w (bv_signed (bv_of_Z src_w (bv_unsigned x))).

Definition i32_extend8_s (x : WasmI32) : WasmI32 :=
  bv_sign_extend 8%positive x.

Definition i32_extend16_s (x : WasmI32) : WasmI32 :=
  bv_sign_extend 16%positive x.

Definition i64_extend8_s (x : WasmI64) : WasmI64 :=
  bv_sign_extend 8%positive x.

Definition i64_extend16_s (x : WasmI64) : WasmI64 :=
  bv_sign_extend 16%positive x.

Definition i64_extend32_s (x : WasmI64) : WasmI64 :=
  bv_sign_extend 32%positive x.

(* Comparisons returning WasmI32 (0 or 1) *)
Definition bv_eq {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.eqb (bv_unsigned a) (bv_unsigned b)).

Definition bv_ne {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (negb (Z.eqb (bv_unsigned a) (bv_unsigned b))).

Definition bv_lt_s {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.ltb (bv_signed a) (bv_signed b)).

Definition bv_le_s {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.leb (bv_signed a) (bv_signed b)).

Definition bv_gt_s {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.gtb (bv_signed a) (bv_signed b)).

Definition bv_ge_s {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.geb (bv_signed a) (bv_signed b)).

Definition bv_lt_u {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.ltb (bv_unsigned a) (bv_unsigned b)).

Definition bv_le_u {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.leb (bv_unsigned a) (bv_unsigned b)).

Definition bv_gt_u {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.gtb (bv_unsigned a) (bv_unsigned b)).

Definition bv_ge_u {w : positive} (a b : bv w) : WasmI32 :=
  wasm_bool (Z.geb (bv_unsigned a) (bv_unsigned b)).

Definition bv_eqz {w : positive} (a : bv w) : WasmI32 :=
  wasm_bool (Z.eqb (bv_unsigned a) 0).

(* Useful arithmetic & boolean lemmas *)
Lemma bv_add_signed_no_overflow : forall {w : positive} (a b : bv w),
  -half_modulus w <= bv_signed a + bv_signed b < half_modulus w ->
  bv_signed (bv_add a b) = bv_signed a + bv_signed b.
Proof.
  intros w a b Hrange.
  unfold bv_add.
  assert (Hmod : (bv_unsigned a + bv_unsigned b) mod modulus w =
                 (bv_signed a + bv_signed b) mod modulus w).
  { rewrite <- (bv_signed_mod_eq a), <- (bv_signed_mod_eq b).
    rewrite <- Zplus_mod.
    reflexivity. }
  replace (bv_of_Z w (bv_unsigned a + bv_unsigned b))
     with (bv_of_Z w (bv_signed a + bv_signed b)).
  - apply bv_signed_of_Z_in_range; exact Hrange.
  - apply bv_eq_iff; simpl; exact (eq_sym Hmod).
Qed.

Lemma bv_sub_signed_no_overflow : forall {w : positive} (a b : bv w),
  -half_modulus w <= bv_signed a - bv_signed b < half_modulus w ->
  bv_signed (bv_sub a b) = bv_signed a - bv_signed b.
Proof.
  intros w a b Hrange.
  unfold bv_sub.
  assert (Hmod : (bv_unsigned a - bv_unsigned b) mod modulus w =
                 (bv_signed a - bv_signed b) mod modulus w).
  { rewrite <- (bv_signed_mod_eq a), <- (bv_signed_mod_eq b).
    rewrite <- Zminus_mod.
    reflexivity. }
  replace (bv_of_Z w (bv_unsigned a - bv_unsigned b))
     with (bv_of_Z w (bv_signed a - bv_signed b)).
  - apply bv_signed_of_Z_in_range; exact Hrange.
  - apply bv_eq_iff; simpl; exact (eq_sym Hmod).
Qed.

Lemma bv_and_wasm_bool : forall b1 b2 : bool,
  bv_and (wasm_bool b1) (wasm_bool b2) = wasm_bool (b1 && b2).
Proof.
  intros [] []; apply bv_eq_iff; reflexivity.
Qed.

Lemma wasm_bool_eq_one : forall b : bool,
  wasm_bool b = i32_of_Z 1 <-> b = true.
Proof.
  intros []; split; intro H.
  - reflexivity.
  - reflexivity.
  - apply bv_eq_iff in H; discriminate H.
  - discriminate H.
Qed.

Lemma wasm_truth_true : forall v : WasmI32,
  wasm_truth v = true <-> bv_unsigned v <> 0.
Proof.
  intro v; unfold wasm_truth.
  rewrite negb_true_iff, Z.eqb_neq.
  tauto.
Qed.

Lemma wasm_truth_wasm_bool : forall b : bool,
  wasm_truth (wasm_bool b) = b.
Proof.
  intros []; reflexivity.
Qed.

(* Trap semantics lemmas *)
Lemma bv_div_u_zero : forall {w : positive} (a b : bv w),
  bv_unsigned b = 0 ->
  bv_div_u a b = Err TrapDivByZero.
Proof.
  intros w a b Hb; unfold bv_div_u; rewrite Hb; reflexivity.
Qed.

Lemma bv_div_u_ok : forall {w : positive} (a b : bv w),
  bv_unsigned b <> 0 ->
  bv_div_u a b = Ok (bv_of_Z w (Z.div (bv_unsigned a) (bv_unsigned b))).
Proof.
  intros w a b Hb; unfold bv_div_u.
  destruct (Z.eqb_spec (bv_unsigned b) 0); [contradiction | reflexivity].
Qed.

Lemma bv_rem_u_zero : forall {w : positive} (a b : bv w),
  bv_unsigned b = 0 ->
  bv_rem_u a b = Err TrapDivByZero.
Proof.
  intros w a b Hb; unfold bv_rem_u; rewrite Hb; reflexivity.
Qed.

Lemma bv_rem_u_ok : forall {w : positive} (a b : bv w),
  bv_unsigned b <> 0 ->
  bv_rem_u a b = Ok (bv_of_Z w (Z.modulo (bv_unsigned a) (bv_unsigned b))).
Proof.
  intros w a b Hb; unfold bv_rem_u.
  destruct (Z.eqb_spec (bv_unsigned b) 0); [contradiction | reflexivity].
Qed.

Lemma bv_div_s_zero : forall {w : positive} (a b : bv w),
  bv_unsigned b = 0 ->
  bv_div_s a b = Err TrapDivByZero.
Proof.
  intros w a b Hb; unfold bv_div_s; rewrite Hb; reflexivity.
Qed.

Lemma bv_div_s_overflow : forall {w : positive} (a b : bv w),
  bv_signed a = -half_modulus w ->
  bv_signed b = -1 ->
  bv_div_s a b = Err TrapIntOverflow.
Proof.
  intros w a b Ha Hb.
  assert (Hb_nz : bv_unsigned b <> 0).
  { intro Hz. apply bv_signed_eq_0_iff in Hz. lia. }
  unfold bv_div_s.
  destruct (Z.eqb_spec (bv_unsigned b) 0); [contradiction |].
  rewrite Ha, Hb, !Z.eqb_refl.
  reflexivity.
Qed.

Lemma bv_div_s_ok : forall {w : positive} (a b : bv w),
  bv_unsigned b <> 0 ->
  ~ (bv_signed a = -half_modulus w /\ bv_signed b = -1) ->
  bv_div_s a b = Ok (bv_of_Z w (Z.quot (bv_signed a) (bv_signed b))).
Proof.
  intros w a b Hb Hov.
  unfold bv_div_s.
  destruct (Z.eqb_spec (bv_unsigned b) 0); [contradiction |].
  destruct ((bv_signed a =? -half_modulus w) && (bv_signed b =? -1))%bool eqn:Hcond.
  - apply andb_true_iff in Hcond as [H1 H2].
    apply Z.eqb_eq in H1; apply Z.eqb_eq in H2.
    exfalso; apply Hov; auto.
  - reflexivity.
Qed.

Lemma bv_rem_s_zero : forall {w : positive} (a b : bv w),
  bv_unsigned b = 0 ->
  bv_rem_s a b = Err TrapDivByZero.
Proof.
  intros w a b Hb; unfold bv_rem_s; rewrite Hb; reflexivity.
Qed.

Lemma bv_rem_s_ok : forall {w : positive} (a b : bv w),
  bv_unsigned b <> 0 ->
  bv_rem_s a b = Ok (bv_of_Z w (Z.rem (bv_signed a) (bv_signed b))).
Proof.
  intros w a b Hb; unfold bv_rem_s.
  destruct (Z.eqb_spec (bv_unsigned b) 0); [contradiction | reflexivity].
Qed.

(* Conversion roundtrip lemmas *)
Lemma i64_extend_i32_u_unsigned : forall x : WasmI32,
  bv_unsigned (i64_extend_i32_u x) = bv_unsigned x.
Proof.
  intro x; unfold i64_extend_i32_u, i64_of_Z.
  apply bv_unsigned_of_Z_in_range.
  pose proof (bv_unsigned_range x).
  unfold modulus in *; simpl in *; lia.
Qed.

Lemma i64_extend_i32_s_signed : forall x : WasmI32,
  bv_signed (i64_extend_i32_s x) = bv_signed x.
Proof.
  intro x; unfold i64_extend_i32_s, i64_of_Z.
  apply bv_signed_of_Z_in_range.
  pose proof (bv_signed_range x).
  unfold half_modulus in *; simpl in *; lia.
Qed.

Lemma i32_wrap_i64_extend_u : forall x : WasmI32,
  i32_wrap_i64 (i64_extend_i32_u x) = x.
Proof.
  intro x; apply bv_eq_iff.
  unfold i32_wrap_i64, i32_of_Z.
  rewrite i64_extend_i32_u_unsigned.
  apply bv_unsigned_of_Z_in_range.
  exact (bv_unsigned_range x).
Qed.

Lemma i32_wrap_i64_extend_s : forall x : WasmI32,
  i32_wrap_i64 (i64_extend_i32_s x) = x.
Proof.
  intro x; apply bv_eq_iff.
  unfold i32_wrap_i64, i32_of_Z, i64_extend_i32_s, i64_of_Z.
  rewrite !bv_unsigned_of_Z.
  pose proof (modulus_pos 32%positive) as Hm32.
  pose proof (modulus_pos 64%positive) as Hm64.
  assert (Hpow : modulus 64%positive = modulus 32%positive * modulus 32%positive).
  { unfold modulus; simpl; reflexivity. }
  rewrite (Z.mod_eq (bv_signed x) (modulus 64%positive)) by lia.
  replace (bv_signed x - modulus 64%positive * (bv_signed x / modulus 64%positive))
     with (bv_signed x + (- (modulus 32%positive * (bv_signed x / modulus 64%positive))) * modulus 32%positive)
       by (rewrite Hpow; ring).
  rewrite Z.mod_add by lia.
  apply bv_signed_mod_eq.
Qed.

(* WasmGC immutable arrays (backed by list A) *)
Definition wasm_array_new {A : Type} (val : A) (len : WasmI32) : list A :=
  repeat val (Z.to_nat (bv_unsigned len)).

Definition wasm_array_len {A : Type} (arr : list A) : WasmI32 :=
  i32_of_Z (Z.of_nat (List.length arr)).

Definition wasm_array_get {A : Type} (arr : list A) (idx : WasmI32) : WasmRes A :=
  if Z.ltb (bv_unsigned idx) (Z.of_nat (List.length arr)) then
    match nth_error arr (Z.to_nat (bv_unsigned idx)) with
    | Some v => Ok v
    | None => Err TrapOutOfBounds
    end
  else
    Err TrapOutOfBounds.

(* Nullable WasmGC references (backed by option A) *)
Definition wasm_is_null {A : Type} (x : option A) : WasmI32 :=
  wasm_bool (match x with None => true | Some _ => false end).

Definition wasm_unwrap_non_null {A : Type} (x : option A) : WasmRes A :=
  match x with
  | Some v => Ok v
  | None => Err TrapNullRef
  end.

(* Array and nullable-ref lemmas *)
Lemma wasm_array_get_in_bounds : forall {A : Type} (arr : list A) (idx : WasmI32) (v : A),
  nth_error arr (Z.to_nat (bv_unsigned idx)) = Some v ->
  wasm_array_get arr idx = Ok v.
Proof.
  intros A arr idx v H; unfold wasm_array_get.
  assert (Hlt : (Z.to_nat (bv_unsigned idx) < List.length arr)%nat).
  { apply nth_error_Some; rewrite H; discriminate. }
  assert (Hzlt : Z.ltb (bv_unsigned idx) (Z.of_nat (List.length arr)) = true).
  { apply Z.ltb_lt; pose proof (bv_unsigned_range idx); lia. }
  rewrite Hzlt, H; reflexivity.
Qed.

Lemma wasm_array_get_oob : forall {A : Type} (arr : list A) (idx : WasmI32),
  (List.length arr <= Z.to_nat (bv_unsigned idx))%nat ->
  wasm_array_get arr idx = Err TrapOutOfBounds.
Proof.
  intros A arr idx H; unfold wasm_array_get.
  assert (Hzge : Z.ltb (bv_unsigned idx) (Z.of_nat (List.length arr)) = false).
  { apply Z.ltb_ge; pose proof (bv_unsigned_range idx); lia. }
  rewrite Hzge; reflexivity.
Qed.

Lemma wasm_array_len_new : forall {A : Type} (val : A) (len : WasmI32),
  wasm_array_len (wasm_array_new val len) = len.
Proof.
  intros A val len; apply bv_eq_iff.
  unfold wasm_array_len, wasm_array_new, i32_of_Z.
  rewrite repeat_length, Z2Nat.id.
  - apply bv_unsigned_of_Z_in_range; exact (bv_unsigned_range len).
  - pose proof (bv_unsigned_range len); lia.
Qed.

Lemma nth_error_repeat_aux : forall {A : Type} (val : A) (n k : nat),
  (k < n)%nat ->
  nth_error (repeat val n) k = Some val.
Proof.
  intros A val n.
  induction n as [| n' IH]; intros k Hk.
  - lia.
  - destruct k as [| k']; simpl.
    + reflexivity.
    + apply IH; lia.
Qed.

Lemma wasm_array_get_new : forall {A : Type} (val : A) (len idx : WasmI32),
  bv_unsigned idx < bv_unsigned len ->
  wasm_array_get (wasm_array_new val len) idx = Ok val.
Proof.
  intros A val len idx Hlt; unfold wasm_array_get, wasm_array_new.
  rewrite repeat_length, Z2Nat.id by (pose proof (bv_unsigned_range len); lia).
  assert (Hzlt : Z.ltb (bv_unsigned idx) (bv_unsigned len) = true).
  { apply Z.ltb_lt; exact Hlt. }
  rewrite Hzlt.
  assert (Hnat : (Z.to_nat (bv_unsigned idx) < Z.to_nat (bv_unsigned len))%nat).
  { pose proof (bv_unsigned_range idx); pose proof (bv_unsigned_range len); lia. }
  rewrite (nth_error_repeat_aux val _ _ Hnat).
  reflexivity.
Qed.

Lemma bv_add_0_r : forall {w : positive} (a : bv w),
  bv_add a (bv_of_Z w 0) = a.
Proof.
  intros w a; apply bv_eq_iff.
  unfold bv_add.
  rewrite (bv_unsigned_of_Z_in_range w 0) by (pose proof (modulus_pos w); lia).
  rewrite Z.add_0_r.
  apply bv_unsigned_of_Z_in_range.
  exact (bv_unsigned_range a).
Qed.

Lemma wasm_unwrap_some : forall {A : Type} (v : A),
  wasm_unwrap_non_null (Some v) = Ok v.
Proof.
  reflexivity.
Qed.

Lemma wasm_unwrap_none : forall {A : Type},
  wasm_unwrap_non_null (@None A) = Err TrapNullRef.
Proof.
  reflexivity.
Qed.

(* Stateful effect monad (`StateM`) and combined state + trap monad (`StateResM`) *)
Definition StateM (S A : Type) : Type := S -> A * S.

Definition state_ret {S A : Type} (x : A) : StateM S A :=
  fun s => (x, s).

Definition state_bind {S A B : Type} (m : StateM S A) (f : A -> StateM S B) : StateM S B :=
  fun s => let '(a, s') := m s in f a s'.

Definition StateResM (S A : Type) : Type := S -> WasmRes A * S.

Definition state_res_ok {S A : Type} (x : A) : StateResM S A :=
  fun s => (Ok x, s).

Definition state_res_err {S A : Type} (t : Trap) : StateResM S A :=
  fun s => (Err t, s).

Definition state_res_lift_res {S A : Type} (r : WasmRes A) : StateResM S A :=
  fun s => (r, s).

Definition state_res_lift_state {S A : Type} (m : StateM S A) : StateResM S A :=
  fun s => let '(a, s') := m s in (Ok a, s').

Definition state_res_bind {S A B : Type}
  (m : StateResM S A) (f : A -> StateResM S B) : StateResM S B :=
  fun s =>
    match m s with
    | (Ok a, s') => f a s'
    | (Err t, s') => (Err t, s')
    end.

(* Stateful monad laws (pointwise in state `s`, axiom-free) *)
Lemma state_bind_ret_l : forall {S A B : Type} (x : A) (f : A -> StateM S B) (s : S),
  state_bind (state_ret x) f s = f x s.
Proof.
  reflexivity.
Qed.

Lemma state_bind_ret_r : forall {S A : Type} (m : StateM S A) (s : S),
  state_bind m state_ret s = m s.
Proof.
  intros S A m s; unfold state_bind, state_ret.
  destruct (m s) as [a s']; reflexivity.
Qed.

Lemma state_bind_assoc : forall {S A B C : Type}
  (m : StateM S A) (f : A -> StateM S B) (g : B -> StateM S C) (s : S),
  state_bind (state_bind m f) g s = state_bind m (fun a => state_bind (f a) g) s.
Proof.
  intros S A B C m f g s; unfold state_bind.
  destruct (m s) as [a s']; reflexivity.
Qed.

Lemma state_res_bind_ok_l : forall {S A B : Type} (x : A) (f : A -> StateResM S B) (s : S),
  state_res_bind (state_res_ok x) f s = f x s.
Proof.
  reflexivity.
Qed.

Lemma state_res_bind_err_l : forall {S A B : Type} (t : Trap) (f : A -> StateResM S B) (s : S),
  state_res_bind (state_res_err t) f s = (Err t, s).
Proof.
  reflexivity.
Qed.

Lemma state_res_bind_assoc : forall {S A B C : Type}
  (m : StateResM S A) (f : A -> StateResM S B) (g : B -> StateResM S C) (s : S),
  state_res_bind (state_res_bind m f) g s =
  state_res_bind m (fun a => state_res_bind (f a) g) s.
Proof.
  intros S A B C m f g s; unfold state_res_bind.
  destruct (m s) as [[a | t] s']; reflexivity.
Qed.
