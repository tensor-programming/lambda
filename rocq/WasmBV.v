(* Self-contained, axiom-free fixed-width WebAssembly bitvector library for Rocq/Coq.
   Models Wasm i32 and i64 values with exact two's-complement wrapping semantics
   over modular integers in [0, 2^w).

   Note: Trapping instructions (division/remainder by zero and INT_MIN / -1) are
   not yet wrapped in a trap monad; their Z counterparts follow Coq's Z.quot/Z.rem/
   Z.div/Z.modulo conventions. *)

From Coq Require Import ZArith Bool Lia Eqdep_dec.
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

(* Arithmetic operations *)
Definition bv_add {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (bv_unsigned a + bv_unsigned b).

Definition bv_sub {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (bv_unsigned a - bv_unsigned b).

Definition bv_mul {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (bv_unsigned a * bv_unsigned b).

Definition bv_div_s {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.quot (bv_signed a) (bv_signed b)).

Definition bv_rem_s {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.rem (bv_signed a) (bv_signed b)).

Definition bv_div_u {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.div (bv_unsigned a) (bv_unsigned b)).

Definition bv_rem_u {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.modulo (bv_unsigned a) (bv_unsigned b)).

(* Bitwise operations *)
Definition bv_and {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.land (bv_unsigned a) (bv_unsigned b)).

Definition bv_or {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.lor (bv_unsigned a) (bv_unsigned b)).

Definition bv_xor {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.lxor (bv_unsigned a) (bv_unsigned b)).

(* Shift operations (shift count reduced modulo bit width per Wasm spec) *)
Definition bv_shl {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.shiftl (bv_unsigned a) (bv_unsigned b mod Z.pos w)).

Definition bv_shr_u {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.shiftr (bv_unsigned a) (bv_unsigned b mod Z.pos w)).

Definition bv_shr_s {w : positive} (a b : bv w) : bv w :=
  bv_of_Z w (Z.shiftr (bv_signed a) (bv_unsigned b mod Z.pos w)).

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
