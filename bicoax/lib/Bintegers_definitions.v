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

Require Import Bchapter2.
Require Import Bnaturals.
Require Import ZArith.

Open Scope Z_scope.

(**
  * Integers: introduction
  *)

(**
  The atelierB manual introduces concrete naturals and integers. Moreover, the BBook
  considers naturals as a subset of integers, while all numerical sets in the atelierB manual
  are considered subsets of integers. In Coq, natural numbers and integers are different
  constructed types. Hence we need to provide two things: all previous definitions defined
  upon BBook_N or Bnat redefined upon BBook_Z or BZ, and provided morphisms between
  these types.
  *)

(**
  ** Integers: definitions
  *)

Definition MAXINT := 2147483647.
Definition MININT := -2147483648.

Inductive BN: Ensemble Z :=
  NATURAL_intro: forall (x: Z), x >= 0 -> BN x.
Notation "'ℕ'" := BN (at level 6): eB_scope.

Inductive BN1: Ensemble Z :=
  NATURAL1_intro: forall (x: Z), x > 0 -> BN1 x.
Notation "'ℕ1'" := BN1 (at level 6): eB_scope. (* or ℕ₁ *)

Inductive interval (x y:Z): Ensemble Z :=
  interval_intro: forall (z: Z), x <= z -> z <= y -> interval x y z.
Notation "x ‥ y" := (interval x y) (at level 41, no associativity): eB_scope.

Inductive BConcreteNaturals: Ensemble Z :=
  NAT_intro: forall (x: Z), 0 <= x -> x <= MAXINT -> BConcreteNaturals x.
Notation "'NAT'" := BConcreteNaturals (at level 6): eB_scope.

Inductive BConcreteNaturals1: Ensemble Z :=
  NAT1_intro: forall (x: Z), 0 < x -> x <= MAXINT -> BConcreteNaturals1 x.
Notation "'NAT1'" := BConcreteNaturals1 (at level 6): eB_scope.

Definition BZ:=Full_set Z.
Notation "'ℤ'" := BZ (at level 6): eB_scope.

Definition BConcreteIntegers: Ensemble Z:=interval MININT MAXINT.
Notation "'INT'" := BConcreteIntegers (at level 6): eB_scope.

(**
  Recapitulating the existing morphisms so far:
  BBook_N -> nat : nat_of_BBook_N  (as Bcardinal)
  nat -> BBook_N : BBook_N_of_nat  (as a fixpoint building upon Bchoice)

  nat -> Z : Z_of_nat
  Z -> nat : nat_of_P (x:Z == Zpos(p) or Zneg(p), nat_of_P applying to p)

  Hence we need:
  BBook_N -> BBook_Z
  BBook_Z -> BBook_N (the purpose of section 3.6 of the BBook)
  and:
  BBook_Z -> Z
  Z -> BBook_Z (it should be easy with the above definitions)
  *)

Variable BBook_Z: Ensemble (Ensemble BIG_type).
Axiom BBook_N_included_in_BBook_Z: Included BBook_N BBook_Z.
Definition BBook_Z1 := Setminus BBook_Z BBook_N.

Variable uminus: Ensemble ((Ensemble BIG_type) * (Ensemble BIG_type)).
Axiom uminus_total_bijection: In (total_bijection BBook_Z BBook_Z) uminus.
(** Note: I think this axiom above could be deduced from the 3 next axioms *)

Definition applicability_uminus_zero: In (partial_function BBook_Z BBook_Z) uminus /\ In (domain uminus) BBook_zero.
Proof.
generalize uminus_total_bijection; intros.
inversion H.
inversion H0.
split; [ assumption | ].
rewrite H4; apply BBook_N_included_in_BBook_Z.
apply BBook_zero_in_N.
Qed.

Axiom uminus_zero: app uminus BBook_zero applicability_uminus_zero = BBook_zero.
Theorem uminus_zero_relational: In uminus (BBook_zero, BBook_zero).
Proof.
rewrite <- uminus_zero at 2.
apply app_trivial_property.
Qed.

Axiom uminus_total_bijection_negative: In (total_bijection BBook_Z1 BBook_N1) (domain_restriction uminus BBook_Z1).
Axiom uminus_positive_restricted_equality: (domain_restriction uminus BBook_N1) = (Brelations.inverse (domain_restriction uminus BBook_N1)).

(**
  ** Integers: validity
  *)
