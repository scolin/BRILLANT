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

Require Export Brelations.
Require Export Bnaturals_recfuns.

(**
  * Iterate of a relation
  *)

(**
  ** Iterate: definitions
  *)

Fixpoint iter (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: nat) {struct n} :=
  match n with
  | O => id s
  | (S m) => composition r (iter S s r m)
  end.
Implicit Arguments iter [S].

Theorem iter_is_a_relation: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: nat),
  In (relation s s) r -> In (relation s s) (iter s r n).
Proof.
intros S s r n H.
induction n.
simpl.
do 2 constructor; red; intros.
induction H0; assumption.
simpl.
do 2 constructor; red; intros.
inversion H0.
do 2 (induction H1).
inversion IHn; inversion H.
inversion H4; inversion H6.
generalize (H8 _ H3); generalize (H10 _ H1); intros.
inversion H12; inversion H13; split; assumption.
Qed.

Section BBook_iterations.

  Variable S: Type.
  Variable s: Ensemble S.
  Variable r: Ensemble (S*S).
  Hypothesis r_relation_over_s: In (relation s s) r.

  Definition compose_r :=
    lambda (relation s s) (fun t => composition r t).


Theorem compose_r_total: In (total_function (relation s s) (relation s s)) compose_r.
Proof.
unfold compose_r; apply lambda_is_total.
intros.
do 2 constructor; red; intros.
inversion H; inversion r_relation_over_s.
inversion H1; inversion H3.
inversion H0.
do 2 (induction H9).
generalize (H7 _ H9); generalize (H5 _ H11); intros.
inversion H12; inversion H13; split; assumption.
Qed.

  Definition BBook_iter := BBook_N_f (Ensemble (S*S)) (relation s s) (id(s)) compose_r.

  Definition Bnat_iter := nat_f (Ensemble (S*S)) (relation s s) (id(s)) compose_r.

(**
  ** Iterate: validity
  *)

Theorem BBook_iter_total: In (total_function BBook_N (relation s s)) BBook_iter.
Proof.
unfold BBook_iter.
apply BBook_f_is_total.
do 2 constructor; red; intros.
induction H; assumption.
apply compose_r_total.
Qed.

Theorem BBook_iter_applicable: forall (n: Ensemble BIG_type), In BBook_N n ->
  In (partial_function BBook_N (relation s s)) BBook_iter /\ In (domain BBook_iter) n.
Proof.
intros n H.
generalize (BBook_iter_total); intros.
induction H0.
split; [ assumption | rewrite H1; assumption ].
Qed.

Theorem valid_iter_from_BBook: forall (n: Ensemble BIG_type) (H: In BBook_N n),
  iter s r (nat_of_BBook_N n) =
  app BBook_iter n (BBook_iter_applicable n H).
Proof.
intros n H.
apply identifying_app.
pattern n.
apply BBook_principle_of_mathematical_induction.
rewrite <- nat_zero_BBook_zero.
simpl.
unfold BBook_iter.
rewrite BBook_N_f_lfp.
left; intuition.
do 2 constructor; red; intros.
inversion H0; assumption.
apply compose_r_total.
intros.
replace (nat_of_BBook_N (app BBook_succ n0 (BBook_succ_applicable n0 H0))) with
  (Datatypes.S (nat_of_BBook_N n0)).
simpl.
unfold BBook_iter.
rewrite BBook_N_f_lfp.
right.
constructor.
exists n0; split.
constructor.
constructor; apply app_trivial_property.
assumption.
constructor.
exists (iter s r (nat_of_BBook_N n0)).
split.
assumption.
constructor.
apply iter_is_a_relation; assumption.
reflexivity.
do 2 constructor; red; intros.
induction H2; assumption.
apply compose_r_total.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity; reflexivity.
assumption.
Qed.

Theorem valid_iter_from_nat: forall (n: nat),
  iter s r n =
  app BBook_iter (BBook_N_of_nat n) (BBook_iter_applicable (BBook_N_of_nat n) (In_BBook_nat_coercion n)).
Proof.
intros n.
induction n.
simpl.
apply identifying_app.
fold BBook_zero.
unfold BBook_iter.
rewrite BBook_N_f_lfp.
left; intuition.
do 2 constructor; red; intros.
inversion H; assumption.
apply compose_r_total.
simpl.
apply identifying_app.
rewrite Union_commutative.
rewrite BBook_succ_nat_S_nondependent.
rewrite nat_2coercions_identity.
unfold BBook_iter.
rewrite BBook_N_f_lfp.
right.
constructor.
exists (BBook_N_of_nat n).
split.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
constructor.
constructor; apply app_trivial_property.
apply In_BBook_nat_coercion.
apply BBook_succ_in_N.
constructor.
exists (iter s r n).
split.
rewrite IHn.
apply app_trivial_property.
constructor.
apply iter_is_a_relation; assumption.
reflexivity.
do 2 constructor; red; intros.
induction H; assumption.
apply compose_r_total.
apply In_BBook_nat_coercion.
Qed.


Theorem Bnat_iter_total: In (total_function (Full_set nat) (relation s s)) Bnat_iter.
Proof.
unfold Bnat_iter.
apply nat_f_is_total.
do 2 constructor; red; intros.
induction H; assumption.
apply compose_r_total.
Qed.

Theorem Bnat_iter_applicable: forall (n: nat),
  In (partial_function (Full_set nat) (relation s s)) Bnat_iter /\ In (domain Bnat_iter) n.
Proof.
intros n.
generalize (Bnat_iter_total); intros.
induction H.
split; [ assumption | rewrite H0; constructor ].
Qed.

Theorem valid_Bnat_iter: forall (n: nat),
  iter s r n =
  app Bnat_iter n (Bnat_iter_applicable n).
Proof.
intros n.
apply identifying_app.
induction n.
simpl.
unfold Bnat_iter.
rewrite nat_f_lfp.
left; intuition.
do 2 constructor; red; intros.
inversion H; assumption.
apply compose_r_total.
intros.
simpl.
unfold Bnat_iter.
rewrite nat_f_lfp.
right.
constructor.
exists n; split.
constructor.
constructor.
exists (iter s r n).
split.
assumption.
constructor.
apply iter_is_a_relation; assumption.
reflexivity.
do 2 constructor; red; intros.
induction H; assumption.
apply compose_r_total.
Qed.

End BBook_iterations.
