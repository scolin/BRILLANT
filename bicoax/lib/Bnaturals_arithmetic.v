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
Require Import Bfinite_subsets.
Require Import Bnaturals_basics.
Require Import Bnaturals_recfuns.
Require Import Arith.
Require Import coq_missing_arith.

Open Local Scope nat_scope.

(**
  * Pure BBook version of arithmetic operations: definitions
  *)

(**
  This is not plus which is defined, but plus(m). Hence it is not
  exactly a triple but rather a relation parameterized by a natural
  number. At least this modelization is easier
  *)

Theorem total_BBook_succ: In (total_function (Power_finite BIG) (Power_finite BIG)) BBook_succ.
Proof.
unfold BBook_succ.
apply lambda_is_total.
intros.
apply augmented_set_in_finite_sets.
constructor.
constructor.
assumption.
Qed.

Theorem total_BBook_succ2: In (total_function BBook_N BBook_N) (domain_restriction BBook_succ BBook_N).
Proof.
constructor.
constructor.

do 2 constructor.
red; intros.
induction H.
inversion H.
split.
assumption.
do 2 constructor; intros.
induction H5.
apply H5.
unfold genat; apply abstract_lambda.
right.
rewrite H4.
red; apply image_intro with x.
split.
induction H0.
induction H0.
apply H0.
exists x1; assumption.
constructor; [ assumption | reflexivity ].

intros.
inversion H; inversion H0.
inversion H3; inversion H7.
rewrite H12; rewrite H16; reflexivity.
apply Extensionality_Ensembles; split; red; intros.
induction H.
induction H.
inversion H.
assumption.
constructor; exists (app BBook_succ x (BBook_succ_applicable x H)).
constructor.
apply app_trivial_property.
assumption.
Qed.

(**
  ** Addition
  *)

Section BBook_addition.
(* a is m *)
(* a_in_s is m_in_BBook_N *)
(* g is BBook_succ with restricted to BBook_N (SC: this is a difference with the BBook ?)
    Remember that BBook_succ is more than the sole successor over natural numbers.
    It is also the function upon which natural numbers are built. *)
(* g_total is total_BBook_succ2 *)
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

(**
  definition of plus(m), BBook: section 3.5.7, p.161, array 1, row 1

  This definition is different. Let Bigs be the set of finite subsets of BIG. By definition,
  succ ∈ Bigs → Bigs (and *not* ℕ → ℕ). This means that the "g" (see section 3.5.6) is a
  total function Bigs → Bigs. We have "a" (i.e. m in this case) ∈ ℕ but also a ∈ Bigs.
  Hence the built "f" function is: f ∈ ℕ → Bigs. Hence plus(m) ∈ ℕ → Bigs, hence
  plus ∈ ℕ →(ℕ → Bigs), at best, which contradicts the desired property for "plus".

  There are two possible fixes for this:
  - Assess that the codomain of "f" is actually a subset of the definition set of "g", but I
    think the section 3.5.6 is too general for that. An alternative would be to realize this
    proof for plus only and from there it should be okay.
  - Build "plus" upon "ℕ ◁ succ", which is what we did here, hence we can reuse directly
    the results of section 3.5.6.
  *)
Definition BBook_plus := BBook_N_f (Ensemble BIG_type) BBook_N m (domain_restriction BBook_succ BBook_N).

Theorem BBook_plus_total: In (total_function BBook_N BBook_N) BBook_plus.
Proof.
unfold BBook_plus.
apply BBook_f_is_total.
assumption.
apply total_BBook_succ2.
Qed.

End BBook_addition.

(**
  ** Multiplication
  *)

Section BBook_multiplication.
(* a is BBook_zero *)
(* a_in_s in BBook_zero_in_N *)
(* g is BBook_plus *)
(* g_total is BBook_plus_total *)
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

(**
  definition of mult(m), BBook: section 3.5.7, p.161, array 1, row 2
  *)
Definition BBook_mult := BBook_N_f (Ensemble BIG_type) BBook_N BBook_zero (BBook_plus m).

Theorem BBook_mult_total: In (total_function BBook_N BBook_N) BBook_mult.
Proof.
unfold BBook_mult.
apply BBook_f_is_total.
apply BBook_zero_in_N.
apply BBook_plus_total.
assumption.
Qed.

End BBook_multiplication.

(**
  ** Exponentiation
  *)

Section BBook_exponentiation.
(* a is the successor of BBook_zero (BBook one) *)
(* a_in_s in (BBook_succ_in_N BBook_zero_in_N) *)
(* g is BBook_mult *)
(* g_total is BBook_mult_total *)
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

(**
  definition of exp(m), BBook: section 3.5.7, p.161, array 1, row 3
  *)
Definition BBook_exp := BBook_N_f (Ensemble BIG_type) BBook_N (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)) (BBook_mult m).

Theorem BBook_exp_total: In (total_function BBook_N BBook_N) BBook_exp.
Proof.
unfold BBook_exp.
apply BBook_f_is_total.
apply BBook_succ_in_N.
apply BBook_mult_total.
assumption.
Qed.

End BBook_exponentiation.

(**
  relational definition of plus, BBook: section 3.5.7, p.161
  *)
Definition BB_plus_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, plus_m_n) => (BBook_plus m) = plus_m_n end.

Definition BB_plus := (domain_restriction BB_plus_B BBook_N).

(**
  relational definition of mult, BBook: section 3.5.7, p.161
  *)
Definition BB_mult_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, mult_m_n) => (BBook_mult m) = mult_m_n end.

Definition BB_mult := (domain_restriction BB_mult_B BBook_N).

(**
  relational definition of exp, BBook: section 3.5.7, p.161
  *)
Definition BB_exp_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, exp_m_n) => (BBook_exp m) = exp_m_n end.

Definition BB_exp := (domain_restriction BB_exp_B BBook_N).

(**
  Note: the above definitions are slightly different from the BBook
  because there is an additional domain restriction to BBook_N. Why ?
  Because actually the [m] might actually not be a natural at all,
  just any set of BIG elements. Remember that succ is defined for any
  set of BIG elements, not oney the ones produced through the use of
  the choice operator to create BBook_N. I don't know if it can be
  seen as a shortcoming of the definitions of natural numbers in the
  BBook, but not constraining the domain to BBook_N has the
  consequence that plus is not a total function over BBook_N but
  rather over (Full_set BIG_type).
*)


(**
  * Pure BBook version of arithmetic operations: validity
  *)

(**
  ** Addition
  *)

Theorem BB_plus_applicable: forall (m: Ensemble BIG_type), In BBook_N m ->
  In (partial_function BBook_N (partial_function BBook_N BBook_N)) BB_plus /\ In (domain BB_plus) m.
Proof.
intros.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
inversion H0.
split.
assumption.
inversion H3.
generalize (BBook_plus_total a H4); intros.
induction H6; assumption.

intros.
inversion H0; inversion H1.
inversion H4; inversion H8.
reflexivity.

constructor; exists (BBook_plus m).
constructor.
constructor.
assumption.
Qed.

Theorem BBook_plus_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n ->
  In (partial_function BBook_N BBook_N) (BBook_plus m)
/\ In (domain (BBook_plus m)) n.
Proof.
intros.
generalize (BBook_plus_total m H).
intros.
inversion H1.
split; [ assumption | rewrite H3; assumption ].
Qed.

Theorem indirect_BBook_plus_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n ->
  In (partial_function BBook_N BBook_N) (app BB_plus m (BB_plus_applicable m H))
/\ In (domain (app BB_plus m (BB_plus_applicable m H))) n.
Proof.
intros.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply BBook_plus_applicable; assumption.
apply identifying_app.
unfold BB_plus.
constructor.
constructor.
assumption.
Qed.

(**
  We will use the more usual shape f(a ++ b) = f(a) + f(b), f being the homomorphism
  *)
Theorem valid_BB_plus_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  (nat_of_BBook_N (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)))
= (plus (nat_of_BBook_N m) (nat_of_BBook_N n)).
Proof.
intros m n H H0.
replace (nat_of_BBook_N
  (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)))
with (nat_of_BBook_N (app (BBook_plus m) n (BBook_plus_applicable m n H H0))).
symmetry.
apply valid_nat_eq_r.
rewrite BBook_N_2coercions_identity.
apply identifying_app.
pattern n.
apply BBook_principle_of_mathematical_induction.
rewrite <- nat_zero_BBook_zero.
replace (nat_of_BBook_N m + 0) with (nat_of_BBook_N m); [ | ring ].
rewrite BBook_N_2coercions_identity; [ | assumption ].
unfold BBook_plus.
rewrite BBook_N_f_lfp.
left.
intuition.
assumption.
apply total_BBook_succ2.
intros.
unfold BBook_plus.
rewrite BBook_N_f_lfp.
right.
constructor.
exists n0; split.
constructor.
constructor; apply app_trivial_property.
assumption.
constructor.
exists (BBook_N_of_nat (nat_of_BBook_N m + nat_of_BBook_N n0)).
split.
assumption.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- plus_Snm_nSm.
rewrite plus_Sn_m.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
constructor.
apply app_trivial_property.
apply In_BBook_nat_coercion.
apply BBook_succ_in_N.
assumption.
apply total_BBook_succ2.
assumption.
apply application_in_codomain.
assert (In BBook_N (app (BBook_plus m) n (BBook_plus_applicable m n H H0))).
apply application_in_codomain.
assert (In BBook_N  (app (app BB_plus m (BB_plus_applicable m H)) n
     (indirect_BBook_plus_applicable m n H H0))).
apply application_in_codomain.
apply valid_BBook_eq_l.
assumption.
assumption.
apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BB_plus_BBook: forall (m n: nat),
  BBook_N_of_nat (plus m n) =
(app
  (app BB_plus (BBook_N_of_nat m) (BB_plus_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
   (BBook_N_of_nat n)
   (indirect_BBook_plus_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n)
)).
Proof.
intros m n.
apply identifying_app.
replace (app BB_plus (BBook_N_of_nat m) (BB_plus_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
with (BBook_plus (BBook_N_of_nat m)).
induction n.
unfold BBook_plus.
rewrite BBook_N_f_lfp.
left.
rewrite <- BBook_zero_nat_zero.
rewrite plus_0_r.
intuition.
apply In_BBook_nat_coercion.
apply total_BBook_succ2.
unfold BBook_plus.
rewrite BBook_N_f_lfp.
right.
constructor.
exists (BBook_N_of_nat n).
split.
constructor.
constructor.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
apply app_trivial_property.
apply BBook_succ_in_N.
apply In_BBook_nat_coercion.
constructor.
exists (BBook_N_of_nat (m+n)).
split.
assumption.
rewrite <- plus_Snm_nSm.
rewrite plus_Sn_m.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
constructor.
apply app_trivial_property.
apply In_BBook_nat_coercion.
apply BBook_succ_in_N.
apply In_BBook_nat_coercion.
apply total_BBook_succ2.
apply identifying_app.
constructor.
constructor.
apply In_BBook_nat_coercion.
Qed.

(** We need this later on for multiplication *)
Theorem BB_plus_in_BBook_plus: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  In (BBook_plus m) (n, app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)).
Proof.
intros m n H H0.
replace (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0))
  with (app (BBook_plus m) n (BBook_plus_applicable m n H H0)).
apply app_trivial_property.
apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

(**
  ** Multiplication
  *)

Theorem BB_mult_applicable: forall (m: Ensemble BIG_type), In BBook_N m ->
  In (partial_function BBook_N (partial_function BBook_N BBook_N)) BB_mult /\ In (domain BB_mult) m.
Proof.
intros.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
inversion H0.
split.
assumption.
inversion H3.
generalize (BBook_mult_total a H4); intros.
induction H6; assumption.

intros.
inversion H0; inversion H1.
inversion H4; inversion H8.
reflexivity.

constructor; exists (BBook_mult m).
constructor.
constructor.
assumption.
Qed.

Theorem BBook_mult_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n ->
  In (partial_function BBook_N BBook_N) (BBook_mult m)
/\ In (domain (BBook_mult m)) n.
Proof.
intros.
generalize (BBook_mult_total m H).
intros.
inversion H1.
split; [ assumption | rewrite H3; assumption ].
Qed.

Theorem indirect_BBook_mult_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n ->
  In (partial_function BBook_N BBook_N) (app BB_mult m (BB_mult_applicable m H))
/\ In (domain (app BB_mult m (BB_mult_applicable m H))) n.
Proof.
intros.
replace (app BB_mult m (BB_mult_applicable m H)) with (BBook_mult m).
apply BBook_mult_applicable; assumption.
apply identifying_app.
unfold BB_mult.
constructor.
constructor.
assumption.
Qed.



(** We will use the more usual shape f(a ++ b) = f(a) + f(b), f being the homomorphism *)
Theorem valid_BB_mult_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  (nat_of_BBook_N (app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0)))
= (mult (nat_of_BBook_N m) (nat_of_BBook_N n)).
Proof.
intros m n H H0.
replace (nat_of_BBook_N
  (app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0)))
with (nat_of_BBook_N (app (BBook_mult m) n (BBook_mult_applicable m n H H0))).
symmetry.
apply valid_nat_eq_r.
rewrite BBook_N_2coercions_identity.
apply identifying_app.
pattern n.
apply BBook_principle_of_mathematical_induction.
rewrite <- nat_zero_BBook_zero.
replace (nat_of_BBook_N m * 0) with 0; [ | ring ].
rewrite <- BBook_zero_nat_zero.
unfold BBook_mult.
rewrite BBook_N_f_lfp.
left.
intuition.
apply BBook_zero_in_N.
apply BBook_plus_total; assumption.
intros.
unfold BBook_mult.
rewrite BBook_N_f_lfp.
right.
constructor.
exists n0; split.
constructor.
constructor; apply app_trivial_property.
assumption.
constructor.
exists (BBook_N_of_nat (nat_of_BBook_N m * nat_of_BBook_N n0)).
split.
assumption.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- mult_n_Sm.
rewrite plus_comm.
replace (nat_of_BBook_N m * nat_of_BBook_N n0) with
  (nat_of_BBook_N (app (BBook_mult m) n0 (BBook_mult_applicable m n0 H H1))).
assert (In BBook_N (app (BBook_mult m) n0 (BBook_mult_applicable m n0 H H1))).
apply application_in_codomain.
rewrite <- valid_BB_plus_nat with m (app (BBook_mult m) n0 (BBook_mult_applicable m n0 H H1)) H H3.
rewrite BBook_N_2coercions_identity.
rewrite BBook_N_2coercions_identity.
apply BB_plus_in_BBook_plus.
apply application_in_codomain.
apply application_in_codomain.
apply valid_nat_eq_r.
rewrite BBook_N_2coercions_identity.
symmetry.
apply identifying_app.
assumption.
apply application_in_codomain.
apply BBook_zero_in_N.
apply BBook_plus_total; assumption.
assumption.
apply application_in_codomain.
assert (In BBook_N (app (BBook_mult m) n (BBook_mult_applicable m n H H0))).
apply application_in_codomain.
assert (In BBook_N (app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0))).
apply application_in_codomain.
apply valid_BBook_eq_l.
assumption.
assumption.
apply identifying_app.
replace (app BB_mult m (BB_mult_applicable m H)) with (BBook_mult m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BB_mult_BBook: forall (m n: nat),
  BBook_N_of_nat (mult m n) =
(app
  (app BB_mult (BBook_N_of_nat m) (BB_mult_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
   (BBook_N_of_nat n)
   (indirect_BBook_mult_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n)
)).
Proof.
intros m n.
apply identifying_app.
replace (app BB_mult (BBook_N_of_nat m) (BB_mult_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
with (BBook_mult (BBook_N_of_nat m)).
induction n.
unfold BBook_mult.
rewrite BBook_N_f_lfp.
left.
rewrite <- BBook_zero_nat_zero.
rewrite mult_0_r.
rewrite <- BBook_zero_nat_zero.
intuition.
apply BBook_zero_in_N.
apply BBook_plus_total.
apply In_BBook_nat_coercion.
unfold BBook_mult.
rewrite BBook_N_f_lfp.
right.
constructor.
exists (BBook_N_of_nat n).
split.
constructor.
constructor.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
apply app_trivial_property.
apply BBook_succ_in_N.
apply In_BBook_nat_coercion.
constructor.
exists (BBook_N_of_nat (m*n)).
split.
assumption.
rewrite <- mult_n_Sm.
rewrite plus_comm.
rewrite valid_BB_plus_BBook.
apply BB_plus_in_BBook_plus.
apply BBook_zero_in_N.
apply BBook_plus_total.
apply In_BBook_nat_coercion.
apply identifying_app.
constructor.
constructor.
apply In_BBook_nat_coercion.
Qed.

Theorem valid_BBook_mult_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  (nat_of_BBook_N (app (BBook_mult m) n (BBook_mult_applicable m n H H0)))
= (mult (nat_of_BBook_N m) (nat_of_BBook_N n)).
Proof.
intros m n H H0.
replace (app (BBook_mult m) n (BBook_mult_applicable m n H H0)) with
  (app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0)).
rewrite valid_BB_mult_nat.
reflexivity.
symmetry.
apply identifying_app.
replace (app BB_mult m (BB_mult_applicable m H)) with (BBook_mult m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BBook_mult_BBook: forall (m n: nat),
  BBook_N_of_nat (mult m n) =
(app (BBook_mult (BBook_N_of_nat m))
   (BBook_N_of_nat n)
   (BBook_mult_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n)
)).
Proof.
intros m n.
replace (app (BBook_mult (BBook_N_of_nat m)) (BBook_N_of_nat n)
  (BBook_mult_applicable (BBook_N_of_nat m) (BBook_N_of_nat n)
     (In_BBook_nat_coercion m) (In_BBook_nat_coercion n))) with
  (app
    (app BB_mult (BBook_N_of_nat m) (BB_mult_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
     (BBook_N_of_nat n)
     (indirect_BBook_mult_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n)
)).
rewrite valid_BB_mult_BBook.
reflexivity.
symmetry.
apply identifying_app.
replace (app BB_mult (BBook_N_of_nat m) (BB_mult_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m))) with
  (BBook_mult (BBook_N_of_nat m)).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
apply In_BBook_nat_coercion.
Qed.

(** We need this later on for exponentiation  *)
Theorem BB_mult_in_BBook_mult: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  In (BBook_mult m) (n, app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0)).
Proof.
intros m n H H0.
replace (app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0))
  with (app (BBook_mult m) n (BBook_mult_applicable m n H H0)).
apply app_trivial_property.
apply identifying_app.
replace (app BB_mult m (BB_mult_applicable m H)) with (BBook_mult m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

(**
  ** Exponentiation
  *)

Theorem BB_exp_applicable: forall (m: Ensemble BIG_type), In BBook_N m ->
  In (partial_function BBook_N (partial_function BBook_N BBook_N)) BB_exp /\ In (domain BB_exp) m.
Proof.
intros.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
inversion H0.
split.
assumption.
inversion H3.
generalize (BBook_exp_total a H4); intros.
induction H6; assumption.

intros.
inversion H0; inversion H1.
inversion H4; inversion H8.
reflexivity.

constructor; exists (BBook_exp m).
constructor.
constructor.
assumption.
Qed.

Theorem BBook_exp_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n ->
  In (partial_function BBook_N BBook_N) (BBook_exp m)
/\ In (domain (BBook_exp m)) n.
Proof.
intros.
generalize (BBook_exp_total m H).
intros.
inversion H1.
split; [ assumption | rewrite H3; assumption ].
Qed.

Theorem indirect_BBook_exp_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n ->
  In (partial_function BBook_N BBook_N) (app BB_exp m (BB_exp_applicable m H))
/\ In (domain (app BB_exp m (BB_exp_applicable m H))) n.
Proof.
intros.
replace (app BB_exp m (BB_exp_applicable m H)) with (BBook_exp m).
apply BBook_exp_applicable; assumption.
apply identifying_app.
unfold BB_mult.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BB_exp_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  (nat_of_BBook_N (app (app BB_exp m (BB_exp_applicable m H)) n (indirect_BBook_exp_applicable m n H H0)))
= (exp (nat_of_BBook_N m) (nat_of_BBook_N n)).
Proof.
intros m n H H0.
replace (nat_of_BBook_N
  (app (app BB_exp m (BB_exp_applicable m H)) n (indirect_BBook_exp_applicable m n H H0)))
with (nat_of_BBook_N (app (BBook_exp m) n (BBook_exp_applicable m n H H0))).
symmetry.
apply valid_nat_eq_r.
rewrite BBook_N_2coercions_identity.
apply identifying_app.
pattern n.
apply BBook_principle_of_mathematical_induction.
rewrite <- nat_zero_BBook_zero.
simpl exp.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
unfold BBook_exp.
rewrite BBook_N_f_lfp.
left.
replace (app BBook_succ (BBook_N_of_nat 0) (BBook_succ_applicable (BBook_N_of_nat 0) (In_BBook_nat_coercion 0)))
 with (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)).
intuition.
apply identifying_app.
apply app_trivial_property.
apply BBook_succ_in_N.
apply BBook_mult_total; assumption.
apply BBook_succ_in_N.
intros.
unfold BBook_exp.
rewrite BBook_N_f_lfp.
right.
constructor.
exists n0; split.
constructor.
constructor; apply app_trivial_property.
assumption.
constructor.
exists (BBook_N_of_nat (exp (nat_of_BBook_N m) (nat_of_BBook_N n0))).
split.
assumption.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
simpl exp.
replace (exp (nat_of_BBook_N m) (nat_of_BBook_N n0)) with
  (nat_of_BBook_N (app (BBook_exp m) n0 (BBook_exp_applicable m n0 H H1))).
assert (In BBook_N (app (BBook_exp m) n0 (BBook_exp_applicable m n0 H H1))).
apply application_in_codomain.
rewrite <- valid_BB_mult_nat with m (app (BBook_exp m) n0 (BBook_exp_applicable m n0 H H1)) H H3.
rewrite BBook_N_2coercions_identity.
rewrite BBook_N_2coercions_identity.
apply BB_mult_in_BBook_mult.
apply application_in_codomain.
apply application_in_codomain.
apply valid_nat_eq_r.
rewrite BBook_N_2coercions_identity.
symmetry.
apply identifying_app.
assumption.
apply application_in_codomain.
apply BBook_succ_in_N.
apply BBook_mult_total; assumption.
assumption.
apply application_in_codomain.
assert (In BBook_N (app (BBook_exp m) n (BBook_exp_applicable m n H H0))).
apply application_in_codomain.
assert (In BBook_N (app (app BB_exp m (BB_exp_applicable m H)) n (indirect_BBook_exp_applicable m n H H0))).
apply application_in_codomain.
apply valid_BBook_eq_l.
assumption.
assumption.
apply identifying_app.
replace (app BB_exp m (BB_exp_applicable m H)) with (BBook_exp m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BB_exp_BBook: forall (m n: nat),
  BBook_N_of_nat (exp m n) =
(app
  (app BB_exp (BBook_N_of_nat m) (BB_exp_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
   (BBook_N_of_nat n)
   (indirect_BBook_exp_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n)
)).
Proof.
intros m n.
apply identifying_app.
replace (app BB_exp (BBook_N_of_nat m) (BB_exp_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
with (BBook_exp (BBook_N_of_nat m)).
induction n.
unfold BBook_exp.
rewrite BBook_N_f_lfp.
left.
rewrite <- BBook_zero_nat_zero.
simpl exp.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
replace (app BBook_succ (BBook_N_of_nat 0) (BBook_succ_applicable (BBook_N_of_nat 0) (In_BBook_nat_coercion 0)))
 with (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)).
intuition.
apply identifying_app.
apply app_trivial_property.
apply BBook_succ_in_N.
apply BBook_succ_in_N.
apply BBook_mult_total; apply In_BBook_nat_coercion.
unfold BBook_exp.
rewrite BBook_N_f_lfp.
right.
constructor.
exists (BBook_N_of_nat n).
split.
constructor.
constructor.
rewrite nat_S_BBook_succ.
rewrite BBook_N_2coercions_identity.
apply app_trivial_property.
apply BBook_succ_in_N.
apply In_BBook_nat_coercion.
constructor.
exists (BBook_N_of_nat (exp m n)).
split.
assumption.
simpl exp.
rewrite valid_BB_mult_BBook.
apply BB_mult_in_BBook_mult.
apply BBook_succ_in_N.
apply BBook_mult_total; apply In_BBook_nat_coercion.
apply identifying_app.
constructor.
constructor.
apply In_BBook_nat_coercion.
Qed.


Definition BBook_succ_unary (m: Ensemble BIG_type) (H:In BBook_N m) :=
  (app BBook_succ m (BBook_succ_applicable m H)).
Hint Unfold BBook_succ_unary.

Definition BB_plus_in_N (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (application_in_codomain _ _ BBook_N BBook_N (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)).
Hint Unfold BB_plus_in_N.

(**
  definition of +, BBook: section 3.5.7, p.162, array 1, row 1
  *)
Definition BB_plus_bin (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)).
Hint Unfold BB_plus_bin.

Definition BB_mult_in_N (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (application_in_codomain _ _ BBook_N BBook_N (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0)).
Hint Unfold BB_mult_in_N.

(**
  definition of *, BBook: section 3.5.7, p.162, array 1, row 2
  *)
Definition BB_mult_bin (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (app (app BB_mult m (BB_mult_applicable m H)) n (indirect_BBook_mult_applicable m n H H0)).
Hint Unfold BB_mult_bin.

Definition BB_exp_in_N (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (application_in_codomain _ _ BBook_N BBook_N (app BB_exp m (BB_exp_applicable m H)) n (indirect_BBook_exp_applicable m n H H0)).
Hint Unfold BB_exp_in_N.

(**
  definition of ^, BBook: section 3.5.7, p.162, array 1, row 3
  *)
Definition BB_exp_bin (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (app (app BB_exp m (BB_exp_applicable m H)) n (indirect_BBook_exp_applicable m n H H0)).
Hint Unfold BB_exp_bin.

(**
  Note/TODO: show that +,*,^ are total functions under the shape of
  BBook p.161 (should be easy with the previous theorems)
*)


(**
  * Pure BBook version of arithmetic operations: properties
  *)

(**
  Some, if not most of the following proofs, exploit the transcription
  to Coq's nat because it makes things much easier
  *)

(** m + 0 = 0, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBplus_zero_r: forall (m: Ensemble BIG_type) (H:In BBook_N m),
  BB_plus_bin m BBook_zero H BBook_zero_in_N
  = m.
Proof.
intros m H.
unfold BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_plus_nat.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** m + succ(n) = succ(m+n), BBook: section 3.5.7, p.162, array 2 *)
Theorem BBplus_succ_r: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  BB_plus_bin m (BBook_succ_unary n H0) H (BBook_succ_in_N n H0)
  = BBook_succ_unary (BB_plus_bin m n H H0) (BB_plus_in_N m n H H0).
Proof.
intros m n H H0.
unfold BBook_succ_unary; unfold BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_succ_in_N.
rewrite valid_BB_plus_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite valid_BB_plus_nat.
ring.
Qed.

(** m * 0 = 0, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_zero_r: forall (m: Ensemble BIG_type) (H:In BBook_N m),
  BB_mult_bin m BBook_zero H BBook_zero_in_N
  = BBook_zero.
Proof.
intros m H.
unfold BB_mult_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_zero_in_N.
rewrite valid_BB_mult_nat.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** m * succ(n) = m + ( m * n ), BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_succ_r: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  BB_mult_bin m (BBook_succ_unary n H0) H (BBook_succ_in_N n H0)
  = BB_plus_bin m (BB_mult_bin m n H H0) H (BB_mult_in_N m n H H0).
Proof.
intros m n H H0.
unfold BBook_succ_unary, BB_mult_bin, BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_mult_nat.
rewrite valid_BB_plus_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite valid_BB_mult_nat.
ring.
Qed.

(** m + 1 = succ(m), BBook: section 3.5.7, p.162, array 2 *)
Theorem BBplus_one_r: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  BB_plus_bin m (BBook_succ_unary BBook_zero BBook_zero_in_N) H (BBook_succ_in_N BBook_zero BBook_zero_in_N)
  = BBook_succ_unary m H.
Proof.
intros m H.
unfold BB_plus_bin, BBook_succ_unary.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_succ_in_N.
rewrite valid_BB_plus_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** 1 + m = succ(m), BBook: section 3.5.7, p.162, array 2 *)
Theorem BBplus_one_l: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  BB_plus_bin (BBook_succ_unary BBook_zero BBook_zero_in_N) m (BBook_succ_in_N BBook_zero BBook_zero_in_N) H
  = BBook_succ_unary m H.
Proof.
intros m H.
unfold BB_plus_bin, BBook_succ_unary.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_succ_in_N.
rewrite valid_BB_plus_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** 0 + m = m, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBplus_zero_l: forall (m: Ensemble BIG_type) (H:In BBook_N m),
  BB_plus_bin BBook_zero m BBook_zero_in_N H
  = m.
Proof.
intros m H.
unfold BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_plus_nat.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(* m + n = n + m*)
Theorem BBplus_commutative: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  BB_plus_bin m n H H0
  = BB_plus_bin n m H0 H.
Proof.
intros m n H H0.
unfold BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_plus_nat.
rewrite valid_BB_plus_nat.
ring.
Qed.

(** m + ( n + p ) = ( m + n ) + p, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBplus_associative: forall (m n p: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: In BBook_N p),
  BB_plus_bin m (BB_plus_bin n p H0 H1) H (BB_plus_in_N n p H0 H1)
  = BB_plus_bin (BB_plus_bin m n H H0) p (BB_plus_in_N m n H H0) H1.
Proof.
intros m n p H H0 H1.
unfold BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_plus_nat.
rewrite valid_BB_plus_nat.
rewrite valid_BB_plus_nat.
rewrite valid_BB_plus_nat.
ring.
Qed.

(** 0 * m = 0, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_zero_l: forall (m: Ensemble BIG_type) (H:In BBook_N m),
  BB_mult_bin BBook_zero m BBook_zero_in_N H
  = BBook_zero.
Proof.
intros m H.
unfold BB_mult_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_zero_in_N.
rewrite valid_BB_mult_nat.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** m * 1 = m, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_one_r: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  BB_mult_bin m (BBook_succ_unary BBook_zero BBook_zero_in_N) H (BBook_succ_in_N BBook_zero BBook_zero_in_N)
  = m.
Proof.
intros m H.
unfold BB_mult_bin, BBook_succ_unary.
apply valid_BBook_eq_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** 1 * m = m, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_one_l: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  BB_mult_bin (BBook_succ_unary BBook_zero BBook_zero_in_N) m (BBook_succ_in_N BBook_zero BBook_zero_in_N) H
  = m.
Proof.
intros m H.
unfold BB_mult_bin, BBook_succ_unary.
apply valid_BBook_eq_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(** m * n = n * m, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_commutative: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  BB_mult_bin m n H H0
  = BB_mult_bin n m H0 H.
Proof.
intros m n H H0.
unfold BB_mult_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_mult_nat.
rewrite valid_BB_mult_nat.
ring.
Qed.

(** m * ( n * p ) = ( m * n ) * p, BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_associative: forall (m n p: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: In BBook_N p),
  BB_mult_bin m (BB_mult_bin n p H0 H1) H (BB_mult_in_N n p H0 H1)
  = BB_mult_bin (BB_mult_bin m n H H0) p (BB_mult_in_N m n H H0) H1.
Proof.
intros m n p H H0 H1.
unfold BB_mult_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_mult_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_mult_nat.
ring.
Qed.

(** m * ( n + p ) = ( m * n ) + ( m * p ), BBook: section 3.5.7, p.162, array 2 *)
Theorem BBmult_distributive: forall (m n p: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: In BBook_N p),
  BB_mult_bin m (BB_plus_bin n p H0 H1) H (BB_plus_in_N n p H0 H1)
  = BB_plus_bin (BB_mult_bin m n H H0) (BB_mult_bin m p H H1) (BB_mult_in_N m n H H0) (BB_mult_in_N m p H H1).
Proof.
intros m n p H H0 H1.
unfold BB_mult_bin, BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_mult_nat.
rewrite valid_BB_plus_nat.
rewrite valid_BB_plus_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_mult_nat.
ring.
Qed.

(** n <> 0 -> 0^n = 0, BBook: section 3.5.7, p.163, array 1 *)
Theorem BBexp_zero_l: forall (m: Ensemble BIG_type) (H: In BBook_N m), BBook_lt BBook_zero m ->
  BB_exp_bin BBook_zero m BBook_zero_in_N H
  = BBook_zero.
Proof.
intros m H H0.
unfold BB_exp_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_zero_in_N.
rewrite valid_BB_exp_nat.
rewrite <- nat_zero_BBook_zero.
apply exp_0_l.
apply valid_nat_gt_r.
unfold BBook_gt.
rewrite BBook_N_2coercions_identity; [ | assumption ].
rewrite <- BBook_zero_nat_zero; assumption.
Qed.

(** 1^m = 1, BBook: section 3.5.7, p.163, array 1 *)
Theorem BBexp_one_l: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  BB_exp_bin (BBook_succ_unary BBook_zero BBook_zero_in_N) m (BBook_succ_in_N BBook_zero BBook_zero_in_N) H
  = (BBook_succ_unary BBook_zero BBook_zero_in_N).
Proof.
intros m H.
unfold BB_exp_bin, BBook_succ_unary.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply BBook_succ_in_N.
rewrite valid_BB_exp_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- nat_zero_BBook_zero.
apply exp_1_l.
Qed.

(** m^1 = m, BBook: section 3.5.7, p.163, array 1 *)
Theorem BBexp_one_r: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  BB_exp_bin m (BBook_succ_unary BBook_zero BBook_zero_in_N) H (BBook_succ_in_N BBook_zero BBook_zero_in_N)
  = m.
Proof.
intros m H.
unfold BB_exp_bin, BBook_succ_unary.
apply valid_BBook_eq_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_exp_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite <- nat_zero_BBook_zero.
apply exp_1_r.
Qed.

(** m^( n + p ) = m^n * m^p, BBook: section 3.5.7, p.163, array 1 *)
Theorem BBexp_distributive_l: forall (m n p: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: In BBook_N p),
  BB_exp_bin m (BB_plus_bin n p H0 H1) H (BB_plus_in_N n p H0 H1)
  = BB_mult_bin (BB_exp_bin m n H H0) (BB_exp_bin m p H H1) (BB_exp_in_N m n H H0) (BB_exp_in_N m p H H1).
Proof.
intros m n p H H0 H1.
unfold BB_exp_bin, BB_mult_bin, BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_exp_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_plus_nat.
rewrite valid_BB_exp_nat.
rewrite valid_BB_exp_nat.
apply exp_plus_distr_l.
Qed.


(** m^( n * p ) = (m^n)^p, BBook: section 3.5.7, p.163, array 1 *)
Theorem BBexp_assoc: forall (m n p: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: In BBook_N p),
  BB_exp_bin m (BB_mult_bin n p H0 H1) H (BB_mult_in_N n p H0 H1)
  = BB_exp_bin (BB_exp_bin m n H H0) p (BB_exp_in_N m n H H0) H1.
Proof.
intros m n p H H0 H1.
unfold BB_exp_bin, BB_mult_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_exp_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_exp_nat.
rewrite valid_BB_exp_nat.
apply exp_assoc.
Qed.

(** ( m * n )^p = m^p * n^p, BBook: section 3.5.7, p.163, array 1 *)
Theorem BBexp_distributive_r: forall (m n p: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: In BBook_N p),
  BB_exp_bin (BB_mult_bin m n H H0) p (BB_mult_in_N m n H H0) H1
  = BB_mult_bin (BB_exp_bin m p H H1) (BB_exp_bin n p H0 H1) (BB_exp_in_N m p H H1) (BB_exp_in_N n p H0 H1).
Proof.
intros m n p H H0 H1.
unfold BB_exp_bin, BB_mult_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
apply application_in_codomain.
rewrite valid_BB_exp_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_mult_nat.
rewrite valid_BB_exp_nat.
rewrite valid_BB_exp_nat.
apply exp_mult_distr_r.
Qed.
