(*
    Copyright (c) 2008-2025 Samuel Colin

    This file is distributed under the terms of the
    GNU Lesser General Public License Version 2.1

    I made an exception here wrt the rest of BiCoax so as its content can
    be integrated into Coq.
*)

(**
  Note: all modules loaded do not appear in the header of this file but are put
  throughout it, grep for "Require"
  *)
From Stdlib Require Import Arith.


(** This part shall go into Arith/Exp.v *)

Open Scope nat_scope.

(** This part shall go into Euclid.v *)

From Stdlib Require Import Euclid.

(**
  * Division
  *)

Definition is_euclidian_division (n m q r: nat) := n = q * m + r /\ m > r.

Theorem unique_quotient: forall (n m q1 r1 q2 r2: nat),
  is_euclidian_division n m q1 r1 ->
  is_euclidian_division n m q2 r2 ->
  q1 = q2.
Proof.
intros n m q1 r1 q2 r2 H H0.
induction H; induction H0.
assert (q1 <= q2 \/ q2 < q1); [ apply Nat.le_gt_cases | ].
induction H3.
assert (q2 <= q1 \/ q1 < q2); [ apply Nat.le_gt_cases | ].
induction H4.
auto with *.
absurd (m > r1) ; [ apply Arith_base.le_not_gt_stt | assumption ].
apply Nat.add_le_mono_l with (q1 * m).
rewrite <- H; rewrite H0.
apply Nat.le_trans with (q2 * m + 0).
replace (q1 * m + m) with (S q1 * m).
replace (q2 * m + 0) with (q2 * m).
apply Nat.mul_le_mono_r.
auto.
auto.
replace (q1 * m) with (m * q1).
rewrite mult_n_Sm.
rewrite Nat.mul_comm; reflexivity.
rewrite Nat.mul_comm; reflexivity.
auto with *.
absurd (m > r2) ; [ apply Arith_base.le_not_gt_stt | assumption ].
apply Nat.add_le_mono_l with (q2 * m).
rewrite <- H0; rewrite H.
apply Nat.le_trans with (q1 * m + 0).
replace (q2 * m + m) with (S q2 * m).
replace (q1 * m + 0) with (q1 * m).
apply Nat.mul_le_mono_r.
auto.
auto.
replace (q2 * m) with (m * q2).
rewrite mult_n_Sm.
rewrite Nat.mul_comm; reflexivity.
rewrite Nat.mul_comm; reflexivity.
auto with *.
Qed.

Theorem unique_modulo: forall (n m q1 r1 q2 r2: nat),
  is_euclidian_division n m q1 r1 ->
  is_euclidian_division n m q2 r2 ->
  r1 = r2.
Proof.
intros n m q1 r1 q2 r2 H H0.
generalize (unique_quotient n m q1 r1 q2 r2 H H0); intros.
induction H; induction H0.
apply Nat.add_cancel_l with (q2 * m).
replace (q2 * m + r1) with (q1 * m + r1).
rewrite <- H; rewrite <- H0; reflexivity.
rewrite H1; reflexivity.
Qed.

Theorem exact_euclidian_division: forall (m q r: nat), m > r -> is_euclidian_division (q * m + r) m q r.
Proof.
intros m q r H.
split; [ reflexivity | assumption ].
Qed.

Theorem explicit_euclidian: forall (m q r q0 r0: nat),
  m > r ->
  is_euclidian_division (q * m + r) m q0 r0 ->
  q = q0 /\ r = r0.
Proof.
intros m q r q0 r0 H H0.
generalize (exact_euclidian_division m q r H); intros.
split.
apply unique_quotient with (q*m+r) m r r0.
apply exact_euclidian_division; assumption.
assumption.
apply unique_modulo with (q*m+r) m q q0.
apply exact_euclidian_division; assumption.
assumption.
Qed.

Theorem sigma_euclid: forall (n m: nat) (H: m > 0),
  is_euclidian_division n m (proj1_sig (quotient m H n)) (proj1_sig (modulo m H n)).
Proof.
intros n m H.
assert (exists r : nat, n = (proj1_sig (quotient m H n)) * m + r /\ m > r).
apply  (proj2_sig (quotient m H n)).
assert (exists q : nat, n = q * m + (proj1_sig (modulo m H n)) /\ m > (proj1_sig (modulo m H n))).
apply  (proj2_sig (modulo m H n)).
do 2 (induction H0).
do 2 (induction H1).
split.
assert (is_euclidian_division n m (proj1_sig (quotient m H n)) x).
split; assumption.
assert (is_euclidian_division n m x0 (proj1_sig (modulo m H n))).
split; assumption.
assert ((proj1_sig (quotient m H n)) = x0).
apply unique_quotient with n m x (proj1_sig (modulo m H n)); assumption.
rewrite H6; assumption.
assumption.
Qed.

Theorem multiples_higher_than_quotient_over_divided_value: forall (n m: nat) (H: m > 0),
  n < m * (S (proj1_sig (quotient m H n))).
Proof.
intros n m H.
generalize (sigma_euclid n m H); intros.
induction H0.
assert (proj1_sig (quotient m H n) * m + proj1_sig (modulo m H n) < m * S (proj1_sig (quotient m H n))).
rewrite <- mult_n_Sm.
rewrite Nat.mul_comm.
apply Nat.add_lt_mono_l.
auto.
rewrite <- H0 in H2; assumption.
Qed.

Theorem quotient_has_min_multiple_property: forall (n m: nat) (H: m > 0),
  (forall (p: nat), n < m * (S p) -> (proj1_sig (quotient m H n)) <= p).
Proof.
intros n m H p H0.
case (Nat.le_gt_cases p (proj1_sig (quotient m H n))); intros H1.
assert (p < proj1_sig (quotient m H n) \/ p = proj1_sig (quotient m H n)).
apply Nat.le_lteq; assumption.
elim H2; intros H3.
absurd (m * (proj1_sig (quotient m H n)) <= n).
apply Nat.lt_nge.
apply Nat.lt_le_trans with (m * S p); [ assumption | ].
apply Nat.mul_le_mono_l.
auto.
generalize (sigma_euclid n m H); intros.
induction H4.
assert (m * proj1_sig (quotient m H n) <= proj1_sig (quotient m H n) * m + proj1_sig (modulo m H n)).
rewrite Nat.mul_comm.
apply Nat.le_add_r.
rewrite <- H4 in H6; assumption.
rewrite H3; auto.
auto with *.
Qed.

Theorem min_multiple_is_quotient: forall (n m q: nat) (H: m > 0),
  n < m * (S q) ->
  (forall (p: nat), n < m * (S p) -> q <= p) ->
  q = (proj1_sig (quotient m H n)).
Proof.
intros n m q H H0 H1.
apply Nat.le_antisymm.
apply H1.
apply multiples_higher_than_quotient_over_divided_value.
apply quotient_has_min_multiple_property.
assumption.
Qed.

Theorem quotient_irrelevant_divisor_positivity: forall (n m1 m2: nat) (H: m1 > 0) (H0: m2 > 0),
  m1 = m2 -> (proj1_sig (quotient m1 H n)) = (proj1_sig (quotient m2 H0 n)).
Proof.
intros n m1 m2 H H0 H1.
assert (exists r : nat, n = (proj1_sig (quotient m1 H n)) * m1 + r /\ m1 > r).
apply  (proj2_sig (quotient m1 H n)).
induction H2; induction H2.
assert (exists r : nat, n = (proj1_sig (quotient m2 H0 n)) * m2 + r /\ m2 > r).
apply  (proj2_sig (quotient m2 H0 n)).
induction H4; induction H4.
assert (proj1_sig (quotient m1 H n) * m1 + x = proj1_sig (quotient m2 H0 n) * m2 + x0).
rewrite <- H2; rewrite <- H4; reflexivity.
assert (x = x0).
apply unique_modulo with n m2 (proj1_sig (quotient m1 H n)) (proj1_sig (quotient m2 H0 n)).
split.
replace (proj1_sig (quotient m1 H n) * m1) with
  (proj1_sig (quotient m1 H n) * m2) in H2.
rewrite <- H2; reflexivity.
auto.
rewrite <- H1; assumption.
split.
rewrite <- H4; reflexivity.
assumption.
rewrite H7 in H6.
replace (proj1_sig (quotient m1 H n) * m1) with
  (proj1_sig (quotient m1 H n) * m2) in H6.
apply Nat.mul_reg_r with m2; [ apply Nat.neq_0_lt_0; assumption | ].
apply Nat.add_cancel_r with x0; assumption.
rewrite <- H1; reflexivity.
Qed.

Theorem modulo_irrelevant_divisor_positivity: forall (n m1 m2: nat) (H: m1 > 0) (H0: m2 > 0),
  m1 = m2 -> (proj1_sig (modulo m1 H n)) = (proj1_sig (modulo m2 H0 n)).
Proof.
intros n m1 m2 H H0 H1.
generalize (quotient_irrelevant_divisor_positivity n m1 m2 H H0 H1); intros.
generalize (sigma_euclid n m1 H); intros.
generalize (sigma_euclid n m2 H0); intros.
induction H3; induction H4.
apply (Nat.add_cancel_l _ _ (proj1_sig (quotient m2 H0 n) * m2)).
rewrite <- H4.
rewrite <- H2.
rewrite <- H1.
symmetry; assumption.
Qed.

Theorem quotient_lt_dividend: forall (n m: nat) (H: m > 0), n >= m -> m > 1 ->
  (proj1_sig (quotient m H n)) < n.
Proof.
intros n m H H0 H1.
generalize (sigma_euclid n m H); intros.
induction H2.
set (y := proj1_sig (quotient m H n)).
replace n with (S (pred n)).
apply PeanoNat.le_lt_n_Sm.
unfold y.
apply quotient_has_min_multiple_property.
rewrite Nat.lt_succ_pred with 0 n.
set (z := m * n).
replace n with (1 * n).
unfold z.
apply Nat.mul_lt_mono_pos_r.
apply Nat.lt_le_trans with m; auto.
auto.
auto.
apply Nat.lt_le_trans with m; auto.
rewrite Nat.lt_succ_pred with 0 n.
reflexivity.
apply Nat.lt_le_trans with m; auto.
Qed.

Theorem quotient_gt_0: forall (n m: nat) (H: m > 0), n >= m ->
  (proj1_sig (quotient m H n)) > 0.
Proof.
intros n m H H0.
generalize (sigma_euclid n m H); intros.
induction H1.
rewrite H1 in H0.
apply Arith_base.le_S_gt_stt.
apply Arith_base.lt_le_S_stt.
apply Arith_base.neq_0_lt_stt.
intros H3.
rewrite <- H3 in H0.
rewrite Nat.mul_0_l in H0.
rewrite Nat.add_0_l in H0.
generalize (Arith_base.gt_not_le_stt _ _ H2); intros.
apply H4; auto.
Qed.


(**
  * Logarithms
  *)

(** This part should go into Arith/Log.v *)

Lemma nat_log_inf :
  forall m, m > 1 ->
  forall n:nat, n > 0 ->
  {q : nat |  exists r : nat, n = Nat.pow m q + r /\ r < (Nat.pow m q) * (m - 1)}.
Proof.
intros m H n.
pattern n in |- *.
apply gt_wf_rec.
intros k H0.
elim (le_gt_dec m k).

intros lemk H1.
assert (m > 0).
auto with *.
elim (H0 (proj1_sig (quotient m H2 k))).
intros.
exists (S x).
elim p.
intros r Hr.
exists (r * m + (proj1_sig (modulo m H2 k))).
induction Hr.
generalize (sigma_euclid k m H2); intros.
induction H5.
split.
set (y := proj1_sig (modulo m H2 k)).
rewrite H5.
unfold y.
rewrite H3.
simpl.
ring.
generalize (Arith_base.lt_le_S_stt _ _ H4); intros.
generalize (Arith_base.gt_le_S_stt _ _ H6); intros.
generalize (Nat.mul_le_mono_r _ _ m H7); intros.
generalize (Nat.add_le_mono _ _ _ _ H9 H8); intros.
simpl in H10.
apply Nat.lt_le_trans with (r * m + (S (proj1_sig (modulo m H2 k)))).
auto with *.
apply Nat.le_le_add_le with m m.
auto.
replace (r * m + S (proj1_sig (modulo m H2 k)) + m ) with (m + r * m + S (proj1_sig (modulo m H2 k))).
replace ((Nat.pow m (S x)) * (m - 1) + m) with ((Nat.pow m x) * (m - 1) * m + m).
assumption.
simpl; ring.
ring.
generalize (sigma_euclid k m H2); intros.
induction H3.
apply Arith_base.le_S_gt_stt.
apply PeanoNat.lt_n_Sm_le.
apply Arith_base.lt_n_S_stt.
apply quotient_lt_dividend; auto.
apply quotient_gt_0.
auto.

intros gtmk H1.
exists 0.
exists (k - 1).
split.
simpl.
rewrite <- PeanoNat.pred_of_minus.
rewrite Nat.succ_pred_pos; auto.
simpl.
rewrite Nat.add_0_r.
do 2 (rewrite <- PeanoNat.pred_of_minus).
apply Arith_base.lt_S_n_stt.
rewrite Nat.succ_pred_pos; auto.
rewrite Nat.succ_pred_pos; auto with *.
Qed.


