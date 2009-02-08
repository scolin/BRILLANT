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
Require Export Bnaturals_iterate.

(**
  * Transitive closures (reflexive and not) of a relation
  *)

(**
  ** Transitive closures: definitions
  *)

(**
  definition of reflexive transitive closure, BBook: section 3.5.10, p.169, array 1

  Note/TODO: these definitions may not be easiest definitions to handle. To confront
  with practice, I guess
  *)
Inductive closure (S: Type) (s: Ensemble S) (r: Ensemble (S*S)): Ensemble (S*S) :=
  | rtc_init: forall (x: S), In s x -> closure S s r (x, x)
  | rtc_comp: forall (x y z:S), In r (x,z) -> In (closure S s r) (z,y) -> closure S s r (x,y).
Implicit Arguments closure [S].

(**
  definition of reflexive transitive closure, BBook: section 3.5.10, p.169, array 3
  *)
Inductive closure1 (S: Type) (s: Ensemble S) (r: Ensemble (S*S)): Ensemble (S*S) :=
  | tc_init: forall (x y: S), In r (x,y) -> closure1 S s r (x, y)
  | tc_comp: forall (x y z:S),  In r (x,z) -> In (closure1 S s r) (z,y) -> closure1 S s r (x,y).
Implicit Arguments closure1 [S].

(**
  definition of reflexive transitive closure, BBook: section 3.5.10, p.169, array 1
  *)
Definition genr (S: Type) (s: Ensemble S) (r: Ensemble (S*S)):=
  lambda (Power_set (times s s)) (fun h => Union (id s) (composition r h)).
Definition BBook_rstar (S: Type) (s: Ensemble S) (r: Ensemble (S*S)):= Bfix (times s s) (genr S s r).

(**
  definition of reflexive transitive closure, BBook: section 3.5.10, p.169, array 3
  *)
Definition genrp (S: Type) (s: Ensemble S) (r: Ensemble (S*S)):=
  lambda (Power_set (times s s)) (fun h => Union r (composition r h)).
Definition BBook_rplus (S: Type) (s: Ensemble S) (r: Ensemble (S*S)):= Bfix (times s s) (genrp S s r).

(**
  ** Transitive closures: validity
  *)

Theorem valid_closure: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)), In (relation s s) r ->
  closure s r = BBook_rstar S s r.
Proof.
intros S s r H.
apply Extensionality_Ensembles; split; red; intros.

(** The shape is different from the shapes of first_special_case or second_special_case,
  hence we have to use the "old" method *)
induction H0.
do 2 constructor.
intros.
induction H1.
apply H1.
unfold genr; apply abstract_lambda.
left.
constructor.
constructor; assumption.
reflexivity.
do 2 constructor.
intros.
induction H2.
apply H2.
unfold genr; apply abstract_lambda.
right.
constructor; exists z.
split; [ assumption | ].
inversion IHclosure.
inversion H3.
apply H5.
do 2 red.
exists x0; assumption.

induction H0.
induction H0.
apply H0.
do 2 red.
assert (In (total_function (Power_set (times s s)) (Power_set (times s s))) (genr S s r)).
unfold genr; apply lambda_is_total.
intros.
induction H1.
constructor; red; intros.
induction H2.
inversion H2; assumption.
do 3 (induction H2).
do 2 (induction H).
generalize (H _ H2); generalize (H1 _ H3); intros.
inversion H4; inversion H5; constructor; assumption.
assert (In (partial_function (Power_set (times s s)) (Power_set (times s s))) (genr S s r) /\ In (domain (genr S s r)) (closure s r)).
inversion_clear H1.
split; [ assumption | ].
rewrite H3.
constructor; red; intros.
induction H1.
constructor; assumption.
do 2 (induction H).
generalize (H _ H1); intros.
inversion IHclosure; inversion H5; constructor; assumption.
exists H2.
unfold genr.
apply abstract_lambda.
red; intros.
induction H3.
induction x0.
induction H3.
rewrite H4; left.
inversion H3; assumption.
do 3 (induction H3).
right with x0; assumption.
Qed.

Theorem valid_closure1: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)), In (relation s s) r ->
  closure1 s r = BBook_rplus S s r.
Proof.
intros S s r H.
apply Extensionality_Ensembles; split; red; intros.

(** The proof is very similar with the proof of validity for closure *)
induction H0.
do 2 constructor.
intros.
induction H1.
apply H1.
unfold genrp; apply abstract_lambda.
left.
assumption.
do 2 constructor.
intros.
induction H2.
apply H2.
unfold genrp; apply abstract_lambda.
right.
constructor; exists z.
split; [ assumption | ].
inversion IHclosure1.
inversion H3.
apply H5.
do 2 red.
exists x0; assumption.

induction H0.
induction H0.
apply H0.
do 2 red.
assert (In (total_function (Power_set (times s s)) (Power_set (times s s))) (genrp S s r)).
unfold genrp; apply lambda_is_total.
intros.
induction H1.
constructor; red; intros.
induction H2.
do 2 (induction H).
apply H; assumption.
do 3 (induction H2).
do 2 (induction H).
generalize (H _ H2); generalize (H1 _ H3); intros.
inversion H4; inversion H5; constructor; assumption.
assert (In (partial_function (Power_set (times s s)) (Power_set (times s s))) (genrp S s r) /\ In (domain (genrp S s r)) (closure1 s r)).
inversion_clear H1.
split; [ assumption | ].
rewrite H3.
constructor; red; intros.
induction H1.
do 2 (induction H).
generalize (H _ H1); tauto.
do 2 (induction H).
generalize (H _ H1); intros.
inversion IHclosure1; inversion H5; constructor; assumption.
exists H2.
unfold genrp; apply abstract_lambda.
red; intros.
induction H3.
induction x0.
left; assumption.
do 3 (induction H3).
right with x0; assumption.
Qed.



