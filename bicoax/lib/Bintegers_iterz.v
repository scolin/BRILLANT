(*
    Copyright (c) 2008,2009 Samuel Colin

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

Require Import Powerset_facts.
Require Import ZArith.
Require Import Bchapter2.
Require Import Bnaturals_iterate.
Require Import Bintegers_basics.

(**
  * Iterate of a relation (integer version)
  *)

(**
  ** Iterate (integer version): definitions
  *)

(**
  When defining the iteration with integers, the temptation is to make the definition total, i.e.
  to define the negative iterate of a relation. When looking at the notations and the theorems for
  the "nat" iteration, the only definition that makes sense with integers would be that a negative iteration
  is the positive iterate of the inverse of the relation. This definition should be matched with the theorems
  that should not change.

  The main difference with this definition is that actually the BBook does not say anything about negative
  iterations. Hence from a PO generation perspective, an additional checking of the positivity of the iteration
  number will probably have to be added.
  *)
Fixpoint iter (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: Z) {struct n} :=
  match n with
  | Z0 => id s
  | Zpos p => Bnaturals_iterate.iter s r (nat_of_P p)
  | Zneg p => Bnaturals_iterate.iter s (Brelations.inverse r) (nat_of_P p)
end.
Implicit Arguments iter [S].

Fixpoint iter' (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: Z) {struct n} :=
  match n with
  | Z0 => id s
  | Zpos p => Bnaturals_iterate.iter s r (nat_of_P p)
  | Zneg p => Brelations.inverse (Bnaturals_iterate.iter s r (nat_of_P p))
  end.
Implicit Arguments iter' [S].

Theorem iter_iter': forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: Z), In (relation s s) r ->
  iter s r n = iter' s r n.
Proof.
intros S s r n H.
induction n.
simpl; reflexivity.
simpl; reflexivity.
simpl.
rewrite Bnaturals_iterate.iterate_inverse; [ reflexivity | assumption ].
Qed.

Theorem iter_is_a_relation: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: Z),
  In (relation s s) r -> In (relation s s) (iter s r n).
Proof.
intros S s r n H.
induction n.
simpl.
specialize (Membership_laws_15 S s); intros H0.
do 3 induction H0; assumption.
simpl; apply Bnaturals_iterate.iter_is_a_relation; assumption.
rewrite iter_iter'; simpl; [ | assumption ].
apply Membership_laws_01; apply Bnaturals_iterate.iter_is_a_relation; assumption.
Qed.

(**
  ** Iterate: validity
  *)
Theorem iter_nat_of_Zpos: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: positive),
  iter s r (Zpos n) = Bnaturals_iterate.iter s r (nat_of_P n).
Proof.
intros S s r n.
simpl; reflexivity.
Qed.

Theorem iter_nat_of_Zneg: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: positive), In (relation s s) r ->
  iter s r (Zneg n) = inverse (Bnaturals_iterate.iter s r (nat_of_P n)).
Proof.
intros S s r n H.
rewrite iter_iter'; [ simpl; reflexivity | assumption ].
Qed.

Theorem iter_nat_of_Z: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: Z),
  n >= 0 -> exists p:nat, iter s r n = Bnaturals_iterate.iter s r p /\ n = Z_of_nat p.
Proof.
intros S s r n H.
destruct n.
exists 0%nat.
simpl; intuition.
exists (nat_of_P p).
simpl.
rewrite Zpos_eq_Z_of_nat_o_nat_of_P; intuition.
specialize (Zlt_neg_0 p); contradiction.
Qed.

Theorem iter_Z_of_nat: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: nat),
  Bnaturals_iterate.iter s r n = iter s r (Z_of_nat n).
Proof.
intros S s r n.
induction n.
simpl; reflexivity.
simpl.
rewrite nat_of_P_o_P_of_succ_nat_eq_succ; simpl; reflexivity.
Qed.

(**
  ** Iterate: properties
  *)

Definition iterate_relation := iter_is_a_relation.

(**
  BBook: section 3.5.8, p.167, array 2, row 1
  *)
Theorem iterate_partial_function: forall (S: Type) (s: Ensemble S) (f: Ensemble (S*S)) (_: In (partial_function s s) f) (n: Z),
  n >= 0 -> In (partial_function s s) (iter s f n).
Proof.
intros S s f H n H0.
specialize (iter_nat_of_Z S s f n H0); intros H1.
destruct H1 as [ p H1 ].
destruct H1 as [ H1 H2 ].
rewrite H1.
apply Bnaturals_iterate.iterate_partial_function; assumption.
Qed.

(**
  BBook: section 3.5.8, p.167, array 2, row 2
  *)
Theorem iterate_total_function: forall (S: Type) (s: Ensemble S) (f: Ensemble (S*S)) (_: In (total_function s s) f) (n: Z),
  n >= 0 -> In (total_function s s) (iter s f n).
Proof.
intros S s f H n H0.
specialize (iter_nat_of_Z S s f n H0); intros H1.
destruct H1 as [ p H1 ].
destruct H1 as [ H1 H2 ].
rewrite H1.
apply Bnaturals_iterate.iterate_total_function; assumption.
Qed.

(**
  BBook: section 3.5.8, p.167, array 2, row 3
  *)
Theorem iterate_partial_injection: forall (S: Type) (s: Ensemble S) (f: Ensemble (S*S)) (_: In (partial_injection s s) f) (n: Z),
  n>=0 -> In (partial_injection s s) (iter s f n).
Proof.
intros S s f H n H0.
specialize (iter_nat_of_Z S s f n H0); intros H1.
destruct H1 as [ p H1 ].
destruct H1 as [ H1 H2 ].
rewrite H1.
apply Bnaturals_iterate.iterate_partial_injection; assumption.
Qed.

(**
  BBook: section 3.5.8, p.167, array 2, row 4
  *)
Theorem iterate_total_surjection: forall (S: Type) (s: Ensemble S) (f: Ensemble (S*S)) (_: In (total_surjection s s) f) (n: Z),
  n >=0 -> In (total_surjection s s) (iter s f n).
Proof.
intros S s f H n H0.
specialize (iter_nat_of_Z S s f n H0); intros H1.
destruct H1 as [ p H1 ].
destruct H1 as [ H1 H2 ].
rewrite H1.
apply Bnaturals_iterate.iterate_total_surjection; assumption.
Qed.

(**
  BBook: section 3.5.8, p.167, array 2, row 5
  *)
Theorem iterate_one: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r),
  (iter s r 1) = r.
Proof.
intros S s r H.
simpl.
apply Equality_laws_compose_05 with s; assumption.
Qed.

(**
  BBook: section 3.5.8, p.167, array 2, row 6
  *)
(*
Theorem iterate_successor: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (n: Z),
  n >= 0 -> iter s r (Zsucc n) = composition (iter s r n) r.
Proof.
intros S s r H n H0.
specialize (iter_nat_of_Z S s r n H0); intros H1.
destruct H1 as [ p (H1, H2) ].


destruct n.
simpl.
replace (composition (id s) r) with r.
apply Equality_laws_compose_05 with s; assumption.
symmetry; apply Equality_laws_compose_19 with s; assumption.
specialize (iter_nat_of_Z S s r (Zpos p)).
intros H0.
rewrite <- Zpos_succ_morphism; simpl.
rewrite nat_of_P_succ_morphism; simpl.
symmetry; apply Bnaturals_iterate.iterate_composition_r_commutes; assumption.
pattern p; apply Pind.
simpl.
replace (composition (inverse r) (id s)) with (inverse r).


specialize (Zlt_le_succ (Zneg p) Z0 (Zlt_neg_0 p)); intros H0.
specialize (Zle_lt_or_eq (Zsucc (Zneg p)) Z0 H0); intros H1.
destruct H1 as [ H1 | H1 ].
replace (Zsucc (Zneg p)) with (Zneg (Ppred p)).

assert (exists q:positive, Zneg q = Zsucc (Zneg p)).
exists (Ppred p).
pattern p; apply Pind.
simpl.
*)

(*
Theorem iterate_composition_r_commutes: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (n: nat),
  composition (iter s r n) r = composition r (iter s r n).
Proof.
Theorem iterate_composition_commutative: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (m n: nat),
  (composition (iter s r m) (iter s r n) = composition (iter s r n) (iter s r m)).
Proof.
*)
(**
  BBook: section 3.5.8, p.167, array 2, row 7
  *)
(*
Theorem iterate_inverse: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (n: nat),
  (inverse (iter s r n)) = (iter s (inverse r) n).
Proof.
*)
(**
  BBook: section 3.5.8, p.167, array 2, row 8
  *)
(*
Theorem iterate_addition: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (m n: nat),
  composition (iter s r m) (iter s r n) = iter s r (m+n).
Proof.
*)
(**
  BBook: section 3.5.8, p.167, array 2, row 9
  *)
(*
Theorem iterate_multiplication: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (m n: nat),
  iter s (iter s r m) n = iter s r (m*n).
Proof.
*)
(**
  BBook: section 3.5.8, p.167, array 2, row 10
  *)
(*
Theorem iterate_inclusion: forall (S: Type) (s: Ensemble S) (p q: Ensemble (S*S)) (_: In (relation s s) p) (_: In (relation s s) q) (n: nat),
  Included p q -> Included (iter s p n) (iter s q n).
Proof.
*)
(**
  BBook: section 3.5.8, p.167, array 2, row 11
  *)
(*
Theorem iterate_image: forall (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (_: In (relation s s) r) (a: Ensemble S) (_: Included a s) (n: nat),
  Included (image r a) a -> Included (image (iter s r n) a) a.
Proof.
*)
