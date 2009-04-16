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

Require Import Bchapter2.
Require Import Bnaturals.
Require Import ZArith.
(** Note: the axiom of indefinite description is used for decidability on BBook_Z *)
Require Import ClassicalEpsilon.

Open Scope eB_scope.
Open Scope Z_scope.

(**
  * Integers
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

(**
  *** Integers: definitions of base sets
  *)

Definition MAXINT := 2147483647.
Definition MININT := -2147483648.

Definition BN: Ensemble Z := Comprehension (fun x => x >= 0).
Transparent BN.
Notation "'ℕ'" := BN (at level 6): eB_scope.

Definition BN1: Ensemble Z := Comprehension (fun x => x > 0).
Transparent BN1.
Notation "'ℕ1'" := BN1 (at level 6): eB_scope. (* or ℕ₁ *)

Definition interval (x y:Z) := Comprehension (fun z => x <= z /\ z <= y).
Transparent interval.
Notation "x ‥ y" := (interval x y) (at level 41, no associativity): eB_scope.

Definition BConcreteNaturals := interval 0 MAXINT.
Transparent BConcreteNaturals.
Notation "'NAT'" := BConcreteNaturals (at level 6): eB_scope.

Definition BConcreteNaturals1 := interval 1 MAXINT.
Transparent BConcreteNaturals1.
Notation "'NAT1'" := BConcreteNaturals1 (at level 6): eB_scope.

Definition BZ:=Full_set Z.
Notation "'ℤ'" := BZ (at level 6): eB_scope.

Definition BConcreteIntegers: Ensemble Z:=interval MININT MAXINT.
Notation "'INT'" := BConcreteIntegers (at level 6): eB_scope.

Theorem inhabited_Z: inhabited Z.
Proof.
exact (inhabits Z0).
Qed.

(**
  *** Integers: uminus definition
  *)

Variable BBook_Z: Ensemble (Ensemble BIG_type).
(**
  BBook: section 3.6, p.171
  *)
Axiom BBook_N_included_in_BBook_Z: Included BBook_N BBook_Z.
Definition BBook_Z1 := Setminus BBook_Z BBook_N.

Variable uminus: Ensemble ((Ensemble BIG_type) * (Ensemble BIG_type)).
(**
  BBook: section 3.6, p.171
  *)
Axiom uminus_total_bijection: In (total_bijection BBook_Z BBook_Z) uminus.
(** Note: I think this axiom above could be deduced from the 3 next axioms +
  one stating that the only possible image of zero by uminus is zero. Well, just
  thinking out loud.
  *)

(**
  three axioms, BBook: section 3.6, p.171
  *)
Axiom uminus_zero: In uminus (BBook_zero, BBook_zero).
Axiom uminus_total_bijection_negative: In (total_bijection BBook_Z1 BBook_N1) (domain_restriction uminus BBook_Z1).
Axiom uminus_positive_restricted_equality: (domain_restriction uminus BBook_N1) = (Brelations.inverse (domain_restriction uminus BBook_Z1)).

Theorem uminus_total_bijection_positive: In (total_bijection BBook_N1 BBook_Z1) (domain_restriction uminus BBook_N1).
Proof.
rewrite uminus_positive_restricted_equality.
apply Membership_laws_04.
exact uminus_total_bijection_negative.
Qed.

Theorem BBook_Z_decomposition: BBook_Z = Union BBook_Z1 (Union BBook_N1 (Singleton BBook_zero)).
Proof.
replace (Union BBook_N1 (Singleton BBook_zero)) with BBook_N.
unfold BBook_Z1.
rewrite commutativity_1.
symmetry; apply excluded_middle_1.
exact BBook_N_included_in_BBook_Z.
unfold BBook_N1.
rewrite commutativity_1; symmetry; apply excluded_middle_1.
red; intros x H.
inversion H; exact BBook_zero_in_N.
Qed.

Theorem BBook_Z_decomposition_simple: BBook_Z = Union BBook_Z1 BBook_N.
Proof.
unfold BBook_Z1.
rewrite commutativity_1.
symmetry; apply excluded_middle_1.
exact BBook_N_included_in_BBook_Z.
Qed.

Lemma BBook_Z1_included_in_BBook_Z: Included BBook_Z1 BBook_Z.
Proof.
red; intros x H; induction H; assumption.
Qed.

Lemma BBook_N1_included_in_BBook_Z: Included BBook_N1 BBook_Z.
Proof.
red; intros x H; induction H; apply BBook_N_included_in_BBook_Z; assumption.
Qed.

Lemma uminus_applicability_zero: In (partial_function BBook_Z BBook_Z) uminus /\ In (domain uminus) BBook_zero.
Proof.
generalize uminus_total_bijection; intros.
do 2 (induction H).
rewrite H1; split; [ assumption | ].
apply BBook_N_included_in_BBook_Z.
apply BBook_zero_in_N.
Qed.

(**
  reader-friendly version of the axiom about uminus(0), BBook: section 3.6, p.171
  *)
Theorem uminus_zero_is_zero: app uminus BBook_zero uminus_applicability_zero = BBook_zero.
Proof.
symmetry; apply identifying_app.
exact uminus_zero.
Qed.

(**
  *** Integers: definitions of extended constructs
  *)

Theorem app_uminus_Z: forall (n: Ensemble BIG_type), In BBook_Z n ->
  In (partial_function BBook_Z BBook_Z) uminus /\ In (domain uminus) n.
Proof.
intros n H.
generalize uminus_total_bijection; intros H0.
inversion H0 as [ f H1 H2 H3 ].
inversion H1 as [ f0 H4 H5 H6 ].
rewrite H5.
split; assumption.
Qed.

Theorem uminus_in_Z: forall (n: Ensemble BIG_type) (H: In BBook_Z n),
  In BBook_Z (app uminus n (app_uminus_Z n H)).
Proof.
intros n H.
apply application_in_codomain.
Qed.

Theorem BZ_of_N: forall (n: Ensemble BIG_type), In BBook_N n -> In BBook_Z n.
Proof.
intros n H; apply BBook_N_included_in_BBook_Z; assumption.
Qed.

Theorem BZ_of_N1: forall (n: Ensemble BIG_type), In BBook_N1 n -> In BBook_Z n.
Proof.
intros n H; induction H; apply BBook_N_included_in_BBook_Z; assumption.
Qed.

Theorem BZ_of_Z1: forall (n: Ensemble BIG_type), In BBook_Z1 n -> In BBook_Z n.
Proof.
intros n H; induction H; assumption.
Qed.

Theorem BN_of_N1: forall (n: Ensemble BIG_type), In BBook_N1 n -> In BBook_N n.
Proof.
intros n H; induction H; assumption.
Qed.

Definition uminus_un (n: Ensemble BIG_type) (H: In BBook_Z n) :=
  app uminus n (app_uminus_Z n H).

(** TODO: move in chapter 2 *)
Theorem Easy_laws_funct_04: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (u: Ensemble S) (x: S),
  Included u s -> In (partial_function s t) f -> In (Intersection u (domain f)) x ->
  forall (applicable_f:(In (partial_function s t) f /\ In (domain f) x)) (applicable_domresf:(In (partial_function s t) (domain_restriction f u) /\ In (domain (domain_restriction f u)) x)),
  app (domain_restriction f u) x applicable_domresf = app f x applicable_f.
Proof.
intros S T s t f u x H H0 H1 applicable_f applicable_domresf.
assert ((Included u s /\ In (partial_function s t) f) /\ In (Intersection u (domain f)) x).
intuition.
generalize (Equality_laws_funct_04 S T s t f u x H2); intros.
induction H3.
induction H3.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ x applicable_f x0).
rewrite (irrelevant_applicability _ _ _ _ _ _ _ x applicable_domresf x1).
assumption.
Qed.

Theorem uminus_in_N1: forall (n: Ensemble BIG_type) (H: In BBook_Z1 n),
  In BBook_N1 (uminus_un n (BZ_of_Z1 n H)).
Proof.
intros n H.
unfold uminus_un.
generalize uminus_total_bijection_negative; intros.
assert (In (partial_function BBook_Z  BBook_Z) uminus /\ In (domain uminus) n).
generalize uminus_total_bijection; intros.
do 2 (induction H1).
rewrite H3; split; [ assumption | ].
apply BZ_of_Z1; assumption.
assert (In (partial_function BBook_Z  BBook_Z) (domain_restriction uminus BBook_Z1) /\ In (domain (domain_restriction uminus BBook_Z1)) n).
inversion H0.
inversion H2.
rewrite H6.
split; [ | assumption ].
apply (Monotonicity_laws_02 (Ensemble BIG_type) (Ensemble BIG_type) BBook_Z BBook_Z BBook_Z1 BBook_N1).
split; red; intros; [ apply BZ_of_Z1 | apply BZ_of_N1 ]; assumption.
assumption.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ n (app_uminus_Z n (BZ_of_Z1 n H)) H1).
(** Doesn't work ???
  rewrite <- Easy_laws_funct_04 with (Ensemble BIG_type) (Ensemble BIG_type)
  BBook_Z1 BBook_N1 uminus BBook_Z1 n H1 H2.
  *)
assert (app (domain_restriction uminus BBook_Z1) n H2 = app uminus n H1).
apply Easy_laws_funct_04.
red; intros; apply BZ_of_Z1; assumption.
intuition.
split; [ assumption | ].
generalize uminus_total_bijection; intros.
do 2 (induction H3).
rewrite H5; apply BZ_of_Z1; assumption.
rewrite <- H3.
assert (In (domain_restriction uminus BBook_Z1) (n, app (domain_restriction uminus BBook_Z1) n H2)).
apply app_trivial_property.
do 5 (induction H0).
generalize (H0 _ H4); intros H8; inversion H8; assumption.
Qed.

Theorem uminus_in_N: forall (n: Ensemble BIG_type) (H: In BBook_Z1 n),
  In BBook_N (uminus_un n (BZ_of_Z1 n H)).
Proof.
intros n H; apply BN_of_N1; apply uminus_in_N1.
Qed.

(** Note/TODO: shameless copy/paste of above *)
Theorem uminus_in_Z1: forall (n: Ensemble BIG_type) (H: In BBook_N1 n),
  In BBook_Z1 (uminus_un n (BZ_of_N1 n H)).
Proof.
intros n H.
unfold uminus_un.
generalize uminus_total_bijection_positive; intros.
assert (In (partial_function BBook_Z  BBook_Z) uminus /\ In (domain uminus) n).
generalize uminus_total_bijection; intros.
do 2 (induction H1).
rewrite H3; split; [ assumption | ].
apply BZ_of_N1; assumption.
assert (In (partial_function BBook_Z  BBook_Z) (domain_restriction uminus BBook_N1) /\ In (domain (domain_restriction uminus BBook_N1)) n).
inversion H0.
inversion H2.
rewrite H6.
split; [ | assumption ].
apply (Monotonicity_laws_02 (Ensemble BIG_type) (Ensemble BIG_type) BBook_Z BBook_Z BBook_N1 BBook_Z1).
split; red; intros; [ apply BZ_of_N1 | apply BZ_of_Z1 ]; assumption.
assumption.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ n (app_uminus_Z n (BZ_of_N1 n H)) H1).
(** Doesn't work ???
  rewrite <- Easy_laws_funct_04 with (Ensemble BIG_type) (Ensemble BIG_type)
  BBook_Z1 BBook_N1 uminus BBook_Z1 n H1 H2.
  *)
assert (app (domain_restriction uminus BBook_N1) n H2 = app uminus n H1).
apply Easy_laws_funct_04.
red; intros; apply BZ_of_N1; assumption.
intuition.
split; [ assumption | ].
generalize uminus_total_bijection; intros.
do 2 (induction H3).
rewrite H5; apply BZ_of_N1; assumption.
rewrite <- H3.
assert (In (domain_restriction uminus BBook_N1) (n, app (domain_restriction uminus BBook_N1) n H2)).
apply app_trivial_property.
do 5 (induction H0).
generalize (H0 _ H4); intros H8; inversion H8; assumption.
Qed.

Lemma BBook_Z_dec_aux: forall (x: Ensemble BIG_type) (H: In BBook_Z x),
  {In BBook_Z1 x} + {In BBook_N x}.
Proof.
intros x H.
assert (In BBook_Z1 x \/ In BBook_N x).
rewrite BBook_Z_decomposition in H.
destruct H.
left; assumption.
right; destruct H.
unfold BBook_N in H; destruct H; assumption.
destruct H; apply BBook_zero_in_N.
pose (select := fun b:bool => if b then (In BBook_Z1 x) else (In BBook_N x)).
assert { b:bool | select b } as ([|],HP).
apply constructive_indefinite_description.
destruct H0.
exists true; trivial.
exists false; trivial.
left; trivial.
right; trivial.
Defined.

Lemma BBook_N_dec: forall (x: Ensemble BIG_type) (H: In BBook_N x),
  {x = BBook_zero} + {In BBook_N1 x}.
Proof.
intros x H.
assert (x = BBook_zero \/ In BBook_N1 x).
assert (In (Union (Singleton BBook_zero) BBook_N1) x).
unfold BBook_N1.
rewrite excluded_middle_1; [ assumption | ].
red; intros y H0; destruct H0; apply BBook_zero_in_N.
destruct H0.
left; destruct H0; intuition.
right; assumption.
pose (select := fun b:bool => if b then (x = BBook_zero) else (In BBook_N1 x)).
assert { b:bool | select b } as ([|],HP).
apply constructive_indefinite_description.
destruct H0.
exists true; trivial.
exists false; trivial.
left; trivial.
right; trivial.
Defined.

Lemma BBook_Z_dec: forall (x: Ensemble BIG_type) (H: In BBook_Z x),
  {x = BBook_zero } + {In BBook_Z1 x} + {In BBook_N1 x}.
Proof.
intros.
generalize (BBook_Z_dec_aux x H); intros.
destruct H0.
left.
right; assumption.
generalize (BBook_N_dec x i); intros.
destruct H0.
left; left; assumption.
right; assumption.
Defined.

(**
  TODO: BBook: section 3.6, p.171, array 1, row 1

  --n = n
*)
Hypothesis double_uminus: forall (n: Ensemble BIG_type) (H: In BBook_N n),
  let In_Z_n := (BZ_of_N n H) in
  let uminus_n_in_Z := (uminus_in_Z n In_Z_n) in
    uminus_un (uminus_un n In_Z_n) uminus_n_in_Z = n.

(**
  ** Integers: validity
  *)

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

Definition BBook_Z_of_Z (x:Z) :=
  match x with
    | Z0 => BBook_zero
    | Zpos p => BBook_N_of_nat (nat_of_P p)
    | Zneg p =>
        let p_in_Z := BZ_of_N (BBook_N_of_nat (nat_of_P p)) (In_BBook_nat_coercion (nat_of_P p)) in
          uminus_un (BBook_N_of_nat (nat_of_P p)) p_in_Z
  end.

Definition Z_of_BBook_Z (x: Ensemble BIG_type) (H: In BBook_Z x): Z.
Proof.
intros x H.
generalize (BBook_Z_dec x H); intros.
destruct H0.
destruct s.
refine Z0.
refine (Zopp (Z_of_nat (nat_of_BBook_N (uminus_un x H)))).
refine (Z_of_nat (nat_of_BBook_N x)).
Defined.

Theorem valid_uminus_BBook:forall (x: Ensemble BIG_type) (H: In BBook_Z x),
  Z_of_BBook_Z (uminus_un x H) (uminus_in_Z x H) = Zopp (Z_of_BBook_Z x H).
Proof.
intros x H.
assert (In BBook_Z x); [ assumption | intros ].
unfold Z_of_BBook_Z.
destruct (BBook_Z_dec x H).
destruct (BBook_Z_dec (uminus_un x H) (uminus_in_Z x H)).
destruct s.
simpl.
destruct s0.
reflexivity.
assert ((uminus_un x H)  = BBook_zero).
unfold uminus_un.
symmetry; apply identifying_app.
rewrite e.
exact uminus_zero.
rewrite H1 in i; destruct i.
generalize BBook_zero_in_N; intros; contradiction.
destruct s0.
assert (x = BBook_zero).
generalize uminus_total_bijection; intros.
inversion H1.
inversion H3.
inversion H5.
apply H9 with BBook_zero.
rewrite <- e; apply app_trivial_property.
exact uminus_zero.
destruct i.
rewrite H1 in H3.
generalize BBook_zero_in_N; intros; contradiction.
generalize (uminus_in_N1 x i); intros.
assert (uminus_un x H = uminus_un x (BZ_of_Z1 x i)).
generalize uminus_total_bijection; intros.
inversion H2.
inversion H3.
inversion H6.
apply H10 with x; apply app_trivial_property.
rewrite <- H2 in H1.
destruct i0; destruct H1; contradiction.
destruct s.
assert ((uminus_un x H)  = BBook_zero).
unfold uminus_un.
symmetry; apply identifying_app.
rewrite e.
exact uminus_zero.
rewrite H1 in i; destruct i.
absurd (In (Singleton BBook_zero) BBook_zero); intuition.
rewrite Zopp_involutive; reflexivity.
destruct (BBook_Z_dec (uminus_un x H) (uminus_in_Z x H)).
destruct s.
assert (x = BBook_zero).
generalize uminus_total_bijection; intros.
inversion H1.
inversion H3.
inversion H5.
apply H9 with BBook_zero.
rewrite <- e; apply app_trivial_property.
exact uminus_zero.
rewrite H1 in i; destruct i.
absurd (In (Singleton BBook_zero) BBook_zero); intuition.
assert (In BBook_N x); [ destruct i; assumption | ].
generalize (double_uminus x H1); intros.
simpl in H2.
replace (uminus_un (uminus_un x H) (uminus_in_Z x H)) with
  (uminus_un (uminus_un x (BZ_of_N x H1)) (uminus_in_Z x (BZ_of_N x H1))).
rewrite H2; reflexivity.
unfold uminus_un in H2 |- *.
symmetry; apply identifying_app.
replace (app uminus x (app_uminus_Z x (BZ_of_N x H1))) with
  (app uminus x (app_uminus_Z x H)).
apply app_trivial_property.
apply irrelevant_applicability.
generalize (uminus_in_Z1 x i); intros.
assert (uminus_un x H = uminus_un x (BZ_of_N1 x i)).
generalize uminus_total_bijection; intros.
inversion H2.
inversion H3.
inversion H6.
apply H10 with x; apply app_trivial_property.
rewrite <- H2 in H1.
destruct i0; destruct H1; contradiction.
Qed.

Theorem positive_in_BBook_N1: forall (p: positive), In BBook_N1 (BBook_N_of_nat (nat_of_P p)).
Proof.
intros p.
constructor; [ apply In_BBook_nat_coercion | ].
assert (nat_of_P p <> 0%nat).
destruct (ZL4 p).
rewrite H; discriminate.
intros H0; apply H.
inversion H0.
apply valid_nat_eq_r.
rewrite <- BBook_zero_nat_zero; symmetry; assumption.
Qed.

Theorem Zcoercion_in_BBook_Z: forall (x:Z), In BBook_Z (BBook_Z_of_Z x).
Proof.
intros x.
rewrite BBook_Z_decomposition_simple.
induction x; simpl.
right; apply BBook_zero_in_N.
right; apply In_BBook_nat_coercion.
left.
generalize (positive_in_BBook_N1 p); intros.
generalize (uminus_in_Z1 (BBook_N_of_nat (nat_of_P p)) H); intros.
assert (
  (uminus_un (BBook_N_of_nat (nat_of_P p)) (BZ_of_N1 (BBook_N_of_nat (nat_of_P p)) H))
  = (uminus_un (BBook_N_of_nat (nat_of_P p)) (BZ_of_N (BBook_N_of_nat (nat_of_P p)) (In_BBook_nat_coercion (nat_of_P p))))
).
apply irrelevant_applicability.
rewrite <- H1; assumption.
Qed.

Theorem valid_uminus_Z:forall (x: Z),
  BBook_Z_of_Z (Zopp x) = uminus_un (BBook_Z_of_Z x) (Zcoercion_in_BBook_Z x).
Proof.
intros x.
induction x.
simpl.
unfold uminus_un; apply identifying_app; exact uminus_zero.
simpl.
unfold uminus_un; apply identifying_app; apply app_trivial_property.
simpl.
generalize (positive_in_BBook_N1 p); intros H.
assert (In BBook_N (BBook_N_of_nat (nat_of_P p))); [ destruct H; assumption | ].
generalize (double_uminus (BBook_N_of_nat (nat_of_P p)) H0); intros H1.
simpl in H1.
rewrite <- H1 at 1.
unfold uminus_un at 3; apply identifying_app.
assert (
  (uminus_un (BBook_N_of_nat (nat_of_P p)) (BZ_of_N (BBook_N_of_nat (nat_of_P p)) (In_BBook_nat_coercion (nat_of_P p))))
  = (uminus_un (BBook_N_of_nat (nat_of_P p)) (BZ_of_N (BBook_N_of_nat (nat_of_P p)) H0))
).
unfold uminus_un at 2; apply identifying_app.
apply app_trivial_property.
rewrite H2; apply app_trivial_property.
Qed.

(*
Variable BBook_succZ: Ensemble (Ensemble BIG_type * Ensemble BIG_type).
Hypothesis BBook_succZ_for_N: forall (n: Ensemble BIG_type) (H: In BBook_N n),
  In BBook_succZ (n, app BBook_succ n (BBook_succ_applicable n H)).
Hypothesis BBook_succZ_for_Z1: forall (n: Ensemble BIG_type) (H: In BBook_N n),
  In BBook_succZ 
    (app uminus n (app_uminus_Z n (BZ_of_N n H)),
    BBook_zero).
*)
(*
Axioms left to express:
  succ(-n) = - pred(n)
  pred(-n) = -succ(n)
  -n <= m
  n <= -m <-> n=0 /\ m=0
  -n <= -m <-> m <= n
  -m+n = n-m
  m+(-n) = m-n
  -m+-n = -(m+n)
  (-m)*n = -(m*n)
  m*(-n) = -(m*n)
  (-m)*(-n) = m*n
  (-m)-n = -(m+n)
  m-(-n) = m+n
  -m-(-n) = n-m
  n>m -> m-n = -(n-m)
  (-n)/m = -(n/m)
  n/(-m) = -(n/m)
  (-n)/(-m) = n/m
*)
