(*
    Copyright (c) 2008 Samuel Colin

    This file is part of BiCoax.

    BiCoax is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    BiCoax is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with BiCoax.  If not, see <http://www.gnu.org/licenses/>.
*)

Require Export Bnaturals_basics.

(* Recursive functions *)

Definition Bpred_nat (c: nat * nat) := match c with | (x,y) => x = (S y) end.

Section N_recursive_functions.

Parameter S: Type.
Parameter s: Ensemble S.
Parameter a: S.
Parameter g: Ensemble (S*S).
Parameter a_in_s: In s a.
Parameter g_total: In (total_function s s) g.

Definition BBook_genf :=
  lambda (Power_set (times BBook_N s))
  (fun h => (Union (Singleton (BBook_zero, a)) (composition BBook_pred (composition h g)))).

(* The same definition using nat instead of BBook_N. This is more complicated because
"pred" is not a function in the sense of the BBook *)
Definition nat_genf :=
  lambda (Power_set (times (Full_set nat) s))
  (fun h => (Union (Singleton (0, a)) (composition Bpred_nat (composition h g)))).

Definition subgenf_nat_of_BBook_N (f: Ensemble (Ensemble BIG_type * S)) :=
  fun cpl => match cpl with
  | (n, sub_n) => In f (BBook_N_of_nat n, sub_n)
  end.

Definition subgenf_BBook_N_of_nat (f: Ensemble (nat * S)) :=
  fun cpl => match cpl with
  | (n, sub_n) => In BBook_N n /\ In f (nat_of_BBook_N n, sub_n)
  end.

Definition genf_nat_of_BBook_N (h: Ensemble ((Ensemble (Ensemble BIG_type * S)) * (Ensemble (Ensemble BIG_type * S)))) :=
  fun cpl => match cpl with
  | (f, hed_f) => In h (subgenf_BBook_N_of_nat f, subgenf_BBook_N_of_nat hed_f)
  end.

Definition genf_BBook_N_of_nat (h: Ensemble ((Ensemble (nat * S)) * (Ensemble (nat * S)))) :=
  fun cpl => match cpl with
  | (f, hed_f) => In h (subgenf_nat_of_BBook_N f, subgenf_nat_of_BBook_N hed_f)
  end.

Theorem BBook_genf_is_total:
  In (total_function (Power_set (times BBook_N s)) (Power_set (times BBook_N s)))
  BBook_genf.
Proof.
constructor.
constructor.
constructor.
constructor.

intros x H.
induction H.
constructor.
assumption.
rewrite H0; constructor.
intros z H1.
induction H1.
induction H1.
constructor.
apply BBook_zero_in_N.
exact a_in_s.
induction H1.
induction H1.
induction H1.
constructor.
inversion H1.
inversion H5.
inversion H8.
replace a0 with (app BBook_succ x0 (BBook_succ_applicable x0 H6)).
apply BBook_succ_in_N.
rewrite H13; unfold BBook_succ; apply abstract_lambda; reflexivity.
inversion H2.
induction H4.
induction H4.
induction g_total.
repeat (induction H7).
generalize (H7 _ H6); intros.
inversion H10; assumption.

intros.
inversion H; inversion H0.
rewrite H4; rewrite H8; reflexivity.

apply Extensionality_Ensembles; split; intros x H.
induction H.
induction H.
inversion H.
assumption.
constructor; exists (Union (Singleton (BBook_zero, a)) (composition BBook_pred (composition x g))).
constructor; [ assumption | reflexivity ].
Qed.

Theorem BBook_genf_applicable: forall (x: Ensemble ((Ensemble BIG_type) * S)) (H: In (Power_set (times BBook_N s)) x),
    In (partial_function (Power_set (times BBook_N s)) (Power_set (times BBook_N s))) BBook_genf
/\  In (domain BBook_genf) x.
Proof.
intros.
split.
generalize BBook_genf_is_total; intros.
induction H0.
assumption.
constructor; exists (Union (Singleton (BBook_zero, a)) (composition BBook_pred (composition x g))).
constructor; [ assumption | reflexivity ].
Qed.

Theorem BBook_genf_is_monotonic: forall (x y: Ensemble ((Ensemble BIG_type) * S))
  (x_ok: In (Power_set (times BBook_N s)) x) (y_ok: In (Power_set (times BBook_N s)) y),
  Included x y ->
  Included
    (app BBook_genf x (BBook_genf_applicable x x_ok))
    (app BBook_genf y (BBook_genf_applicable y y_ok)).
Proof.
intros.
unfold BBook_genf.
do 2 (apply abstract_lambda).
intros z H0.
induction H0.
left; assumption.
right.
induction H0; induction H0.
constructor; exists x0.
induction H0.
split; [ assumption | ].
induction H1; induction H1.
constructor; exists x1.
induction H1.
split; [ | assumption ].
apply H; assumption.
Qed.

Theorem nat_genf_is_total:
  In (total_function (Power_set (times (Full_set nat) s)) (Power_set (times (Full_set nat) s)))
  nat_genf.
Proof.
constructor.
constructor.
constructor.
constructor.

intros x H.
induction H.
constructor.
assumption.
rewrite H0; constructor.
intros z H1.
induction H1.
induction H1.
constructor.
constructor.
exact a_in_s.
induction H1.
induction H1.
induction H1.
constructor.
constructor.
inversion H2.
induction H4.
induction H4.
induction g_total.
repeat (induction H7).
generalize (H7 _ H6); intros.
inversion H10; assumption.

intros.
inversion H; inversion H0.
rewrite H4; rewrite H8; reflexivity.

apply Extensionality_Ensembles; split; intros x H.
induction H.
induction H.
inversion H.
assumption.
constructor; exists (Union (Singleton (0, a)) (composition Bpred_nat (composition x g))).
constructor; [ assumption | reflexivity ].
Qed.

Theorem nat_genf_applicable: forall (x: Ensemble (nat * S)) (H: In (Power_set (times (Full_set nat) s)) x),
    In (partial_function (Power_set (times (Full_set nat) s)) (Power_set (times (Full_set nat) s))) nat_genf
/\  In (domain nat_genf) x.
Proof.
intros.
split.
generalize nat_genf_is_total; intros.
induction H0.
assumption.
constructor; exists (Union (Singleton (0, a)) (composition Bpred_nat (composition x g))).
constructor; [ assumption | reflexivity ].
Qed.

Theorem nat_genf_is_monotonic: forall (x y: Ensemble (nat * S))
  (x_ok: In (Power_set (times (Full_set nat) s)) x) (y_ok: In (Power_set (times (Full_set nat) s)) y),
  Included x y ->
  Included
    (app nat_genf x (nat_genf_applicable x x_ok))
    (app nat_genf y (nat_genf_applicable y y_ok)).
Proof.
intros.
unfold nat_genf.
do 2 (apply abstract_lambda).
intros z H0.
induction H0.
left; assumption.
right.
induction H0; induction H0.
constructor; exists x0.
induction H0.
split; [ assumption | ].
induction H1; induction H1.
constructor; exists x1.
induction H1.
split; [ | assumption ].
apply H; assumption.
Qed.

Theorem In_nat_s_noB: forall (h: Ensemble ((Ensemble BIG_type)*S)), In (Power_set (times BBook_N s)) h ->
  In (Power_set (times (Full_set nat) s)) (subgenf_nat_of_BBook_N h).
Proof.
intros h H.
constructor; red; intros.
induction x.
split.
constructor.
do 2 (red in H0).
induction H.
generalize (H _ H0); intros.
inversion H1.
assumption.
Qed.

Theorem valid_BBook_genf:forall (h: Ensemble ((Ensemble BIG_type)*S)) (H: In (Power_set (times BBook_N s)) h),
  app BBook_genf h (BBook_genf_applicable h H) =
  subgenf_BBook_N_of_nat (app nat_genf (subgenf_nat_of_BBook_N h) (nat_genf_applicable (subgenf_nat_of_BBook_N h) (In_nat_s_noB h H))).
Proof.
intros h H.
unfold BBook_genf; apply abstract_lambda.
unfold nat_genf; apply abstract_lambda.
apply Extensionality_Ensembles; split; red; intros.

induction H0.
induction H0.
do 2 red.
split; [ apply BBook_zero_in_N | ].
left.
rewrite <- nat_zero_BBook_zero; intuition.
induction H0.
inversion H0.
do 2 red.
induction H1.
inversion H1.
inversion H5.
inversion H8.
split.
replace a0 with (app BBook_succ x (BBook_succ_applicable x H6)).
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda; rewrite H13; reflexivity.
right.
constructor; exists (nat_of_BBook_N x).
split.
rewrite H13.
replace x with (BBook_N_of_nat (nat_of_BBook_N x)).
rewrite <- nat_S_BBook_succ_nondependent.
rewrite nat_2coercions_identity.
do 2 red; reflexivity.
rewrite BBook_N_2coercions_identity; [ reflexivity | assumption ].
inversion H2.
induction H15.
constructor; exists x2.
induction H15.
split.
do 2 red.
rewrite BBook_N_2coercions_identity; [ assumption | assumption ].
assumption.

induction x.
do 2 (red in H0).
induction H0.
inversion H1.
left.
inversion H2.
assert (a0 = BBook_zero).
generalize (proj1 (valid_nat_eq 0 (nat_of_BBook_N a0)) H5); intros.
rewrite BBook_N_2coercions_identity in H4.
rewrite <- BBook_zero_nat_zero in H4.
symmetry; assumption.
assumption.
rewrite H4; intuition.
right.
inversion H2.
inversion H5.
induction H7.
constructor; exists (BBook_N_of_nat x0).
split.
inversion H7.
replace a0 with (BBook_N_of_nat (Datatypes.S x0)).
constructor.
constructor.
assert (In BBook_N (BBook_N_of_nat x0)).
apply In_BBook_nat_coercion.
replace (BBook_N_of_nat (Datatypes.S x0))
  with (app BBook_succ (BBook_N_of_nat x0) (BBook_succ_applicable (BBook_N_of_nat x0) H9)).
apply app_trivial_property.
simpl.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; reflexivity.
apply In_BBook_nat_coercion.
symmetry.
assert (In BBook_N (BBook_N_of_nat (Datatypes.S x0))).
apply In_BBook_nat_coercion.
apply (proj2 (valid_BBook_eq a0 (BBook_N_of_nat (Datatypes.S x0)) H0 H9)).
rewrite nat_2coercions_identity; assumption.
inversion H8.
induction H10.
induction H10.
constructor; exists x1.
do 2 (red in H10).
split; assumption.
Qed.

Theorem In_BBook_N_s_Bon: forall (h: Ensemble (nat*S)), In (Power_set (times (Full_set nat) s)) h ->
  In (Power_set (times BBook_N s)) (subgenf_BBook_N_of_nat h).
Proof.
intros h H.
constructor; red; intros.
induction x.
do 2 (red in H0).
induction H0.
split.
assumption.
induction H.
generalize (H _ H1); intros.
inversion H2.
assumption.
Qed.

Theorem valid_nat_genf:forall (h: Ensemble (nat*S)) (H: In (Power_set (times (Full_set nat) s)) h),
  app nat_genf h (nat_genf_applicable h H) =
  subgenf_nat_of_BBook_N (app BBook_genf (subgenf_BBook_N_of_nat h) (BBook_genf_applicable (subgenf_BBook_N_of_nat h) (In_BBook_N_s_Bon h H))).
Proof.
intros h H.
unfold nat_genf; apply abstract_lambda.
unfold BBook_genf; apply abstract_lambda.
apply Extensionality_Ensembles; split; red; intros.

induction H0.
induction H0.
do 2 red.
left.
rewrite BBook_zero_nat_zero; intuition.
induction H0.
induction H0.
do 2 red.
right.
induction H0.
constructor; exists (BBook_N_of_nat x).
split.
inversion H0.
constructor.
constructor.
assert (In BBook_N (BBook_N_of_nat x)).
apply In_BBook_nat_coercion.
replace (BBook_N_of_nat (Datatypes.S x))
  with (app BBook_succ (BBook_N_of_nat x) (BBook_succ_applicable (BBook_N_of_nat x) H3)).
apply app_trivial_property.
simpl.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; reflexivity.
apply In_BBook_nat_coercion.
inversion H1.
induction H3.
induction H3.
constructor; exists x0.
split.
do 2 red.
split.
apply In_BBook_nat_coercion.
rewrite nat_2coercions_identity; assumption.
assumption.

induction x.
inversion H0.
left.
inversion H1.
replace a0 with 0; [ intuition | ].
apply (proj2 (valid_nat_eq 0 a0)).
rewrite  nat_zero_BBook_zero.
rewrite BBook_N_2coercions_identity.
assumption.
apply BBook_zero_in_N.
inversion H1.
induction H4.
induction H4.
right.
constructor; exists (nat_of_BBook_N x0).
split.
inversion H4.
inversion H9.
do 2 red.
inversion H12.
apply (proj2 (valid_nat_eq a0 (Datatypes.S (nat_of_BBook_N x0)))).
simpl.
rewrite BBook_N_2coercions_identity.
rewrite Union_commutative; assumption.
assumption.
inversion H6.
induction H8.
induction H8.
constructor; exists x1.
split.
inversion H8.
assumption.
assumption.
Qed.


End N_recursive_functions.


(* natural arithmetics *)
(* Iterate of a relation *)
(* cardinal of a finite set *)
(* transitive closure of a relation *)

