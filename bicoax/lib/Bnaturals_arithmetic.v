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

Require Export Bnaturals_recfuns.
Require Export coq_missing_arith.

(* SC: this is not plus which is defined, but plus(m). Hence it is not exactly a triple but
  rather a relation parameterized by a natural number. At least this modelization is easier *)

(* Pure BBook version of arithmetic operations *)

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

(* Addition *)

Section BBook_addition.
(* a is m *)
(* a_in_s is m_in_BBook_N *)
(* g is BBook_succ with restricted to BBook_N (SC: this is a difference with the BBook ?)
    Remember that BBook_succ is more than the sole successor over natural numbers.
    It is also the function upon which natural numbers are built. *)
(* g_total is total_BBook_succ2 *)
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

Definition BBook_plus := BBook_N_f (Ensemble BIG_type) BBook_N m (domain_restriction BBook_succ BBook_N).

Theorem BBook_plus_total: In (total_function BBook_N BBook_N) BBook_plus.
Proof.
unfold BBook_plus.
apply BBook_f_is_total.
assumption.
apply total_BBook_succ2.
Qed.

End BBook_addition.

(* Multiplication *)

Section BBook_multiplication.
(* a is BBook_zero *)
(* a_in_s in BBook_zero_in_N *)
(* g is BBook_plus *)
(* g_total is BBook_plus_total *)
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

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

(* Exponentiation *)

Section BBook_exponentiation.
(* a is the successor of BBook_zero (BBook one) *)
(* a_in_s in (BBook_succ_in_N BBook_zero_in_N) *)
(* g is BBook_mult *)
(* g_total is BBook_mult_total *)
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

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

(* The totally relational definitions of plus, mult and exp *)
Definition BB_plus_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, plus_m_n) => (BBook_plus m) = plus_m_n end.

Definition BB_plus := (domain_restriction BB_plus_B BBook_N).

Definition BB_mult_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, mult_m_n) => (BBook_mult m) = mult_m_n end.

Definition BB_mult := (domain_restriction BB_mult_B BBook_N).

Definition BB_exp_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, exp_m_n) => (BBook_exp m) = exp_m_n end.

Definition BB_exp := (domain_restriction BB_exp_B BBook_N).

(* The same, but with nat *)

Section BBook_addition_nat.
(* a is m *)
(* a_in_s is (In (Full_set nat) m ) *)
(* g is Bsucc_nat (see below) *)
(* g_total is the totality of Bsucc_nat  (proved below) *)
Variable m: nat.

Definition Bsucc_nat (c: nat * nat) := match c with | (x,y) => y = (S x) end.
Definition BBook_plus_nat := nat_f nat (Full_set nat) m Bsucc_nat.

Theorem Bsucc_nat_total: In (total_function (Full_set nat) (Full_set nat)) Bsucc_nat.
Proof.
constructor.
constructor.

do 2 constructor.
red; intros.
induction x; inversion H.
constructor; constructor.

intros.
inversion H; inversion H0.
reflexivity.

apply Extensionality_Ensembles; split; red; intros.
constructor.
constructor; exists (S x).
constructor.
Qed.

Theorem BBook_plus_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_plus_nat.
Proof.
unfold BBook_plus_nat.
apply nat_f_is_total.
constructor.
apply Bsucc_nat_total.
Qed.

End BBook_addition_nat.

Section BBook_multiplication_nat.
(* a is 0 *)
(* a_in_s is (In (Full_set nat) 0 ) *)
(* g is BBook_plus_nat *)
(* g_total is BBook_plus_nat_total *)
Variable m: nat.

Definition BBook_mult_nat := nat_f nat (Full_set nat) 0 (BBook_plus_nat m).

Theorem BBook_mult_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_mult_nat.
Proof.
unfold BBook_mult_nat.
apply nat_f_is_total.
constructor.
apply BBook_plus_nat_total.
Qed.

End BBook_multiplication_nat.

Section BBook_exponentiation_nat.
(* a is 1 *)
(* a_in_s is (In (Full_set nat) 1 ) *)
(* g is BBook_mult_nat *)
(* g_total is BBook_mult_nat_total *)
Variable m: nat.

Definition BBook_exp_nat := nat_f nat (Full_set nat) 1 (BBook_mult_nat m).

Theorem BBook_exp_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_exp_nat.
Proof.
unfold BBook_exp_nat.
apply nat_f_is_total.
constructor.
apply BBook_mult_nat_total.
Qed.

End BBook_exponentiation_nat.

(* The totally relational definitions of plus, mult and exp *)
Definition Bnat_plus: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, plus_m_n) => (BBook_plus_nat m) = plus_m_n end.

Definition Bnat_mult: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, mult_m_n) => (BBook_mult_nat m) = mult_m_n end.

Definition Bnat_exp: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, exp_m_n) => (BBook_exp_nat m) = exp_m_n end.

(* Validity of the Coq definitions wrt the above definitions: BBook version *)

(* Addition *)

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

(* We will use the more usual shape f(a ++ b) = f(a) + f(b), f being the homomorphism *)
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

(* We need this later on for multiplication *)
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

(* Multiplication *)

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



(* We will use the more usual shape f(a ++ b) = f(a) + f(b), f being the homomorphism *)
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

(* We need this later on for exponentiation  *)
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

(* Multiplication *)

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

(* Validity of the Coq definitions wrt the above definitions: nat version *)

(* Addition *)

Theorem Bnat_plus_applicable: forall (m: nat),
  In (partial_function (Full_set nat) (partial_function (Full_set nat) (Full_set nat))) Bnat_plus /\ In (domain Bnat_plus) m.
Proof.
intros.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
induction H.
split.
constructor.
generalize (BBook_plus_nat_total a); intros.
induction H; assumption.

intros.
inversion H; inversion H0.
reflexivity.

constructor; exists (BBook_plus_nat m).
constructor.
Qed.

Theorem BBook_plus_nat_applicable: forall (m n: nat),
  In (partial_function (Full_set nat) (Full_set nat)) (BBook_plus_nat m)
/\ In (domain (BBook_plus_nat m)) n.
Proof.
intros.
generalize (BBook_plus_nat_total m).
intros.
inversion H.
split; [ assumption | rewrite H1; constructor ].
Qed.

Theorem indirect_BBook_plus_nat_applicable: forall (m n: nat),
  In (partial_function (Full_set nat) (Full_set nat)) (app Bnat_plus m (Bnat_plus_applicable m))
/\ In (domain (app Bnat_plus m (Bnat_plus_applicable m))) n.
Proof.
intros.
replace (app Bnat_plus m (Bnat_plus_applicable m)) with (BBook_plus_nat m).
apply BBook_plus_nat_applicable; assumption.
apply identifying_app.
constructor.
Qed.

Theorem valid_Bnat_plus_nat_curry: forall (m n: nat),
  (app (BBook_plus_nat m) n (BBook_plus_nat_applicable m n))
= (plus m n).
Proof.
intros m n.
symmetry.
apply identifying_app.
induction n.
unfold BBook_plus_nat.
rewrite nat_f_lfp.
left.
intuition.
constructor.
apply Bsucc_nat_total.
unfold BBook_plus_nat.
rewrite nat_f_lfp.
right.
constructor.
exists n.
split.
constructor.
constructor.
exists (m+n).
split.
assumption.
rewrite <- plus_n_Sm.
constructor.
constructor.
apply Bsucc_nat_total.
Qed.

Theorem valid_Bnat_plus_nat: forall (m n: nat),
  (app (app Bnat_plus m (Bnat_plus_applicable m)) n (indirect_BBook_plus_nat_applicable m n))
= (plus m n).
Proof.
intros m n.
replace (app (app Bnat_plus m (Bnat_plus_applicable m)) n (indirect_BBook_plus_nat_applicable m n))
  with (app (BBook_plus_nat m) n (BBook_plus_nat_applicable m n)).
apply valid_Bnat_plus_nat_curry.
apply identifying_app.
replace (app Bnat_plus m (Bnat_plus_applicable m)) with (BBook_plus_nat m).
apply app_trivial_property.
apply identifying_app.
constructor.
Qed.

(* Multiplication *)

Theorem Bnat_mult_applicable: forall (m: nat),
  In (partial_function (Full_set nat) (partial_function (Full_set nat) (Full_set nat))) Bnat_mult /\ In (domain Bnat_mult) m.
Proof.
intros.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
induction H.
split.
constructor.
generalize (BBook_mult_nat_total a); intros.
induction H; assumption.

intros.
inversion H; inversion H0.
reflexivity.

constructor; exists (BBook_mult_nat m).
constructor.
Qed.

Theorem BBook_mult_nat_applicable: forall (m n: nat),
  In (partial_function (Full_set nat) (Full_set nat)) (BBook_mult_nat m)
/\ In (domain (BBook_mult_nat m)) n.
Proof.
intros.
generalize (BBook_mult_nat_total m).
intros.
inversion H.
split; [ assumption | rewrite H1; constructor ].
Qed.

Theorem indirect_BBook_mult_nat_applicable: forall (m n: nat),
  In (partial_function (Full_set nat) (Full_set nat)) (app Bnat_mult m (Bnat_mult_applicable m))
/\ In (domain (app Bnat_mult m (Bnat_mult_applicable m))) n.
Proof.
intros.
replace (app Bnat_mult m (Bnat_mult_applicable m)) with (BBook_mult_nat m).
apply BBook_mult_nat_applicable; assumption.
apply identifying_app.
constructor.
Qed.

Theorem valid_Bnat_mult_nat_curry: forall (m n: nat),
  (app (BBook_mult_nat m) n (BBook_mult_nat_applicable m n))
= (mult m n).
Proof.
intros m n.
symmetry.
apply identifying_app.
induction n.
unfold BBook_mult_nat.
rewrite nat_f_lfp.
left.
intuition.
constructor.
apply BBook_plus_nat_total.
unfold BBook_mult_nat.
rewrite nat_f_lfp.
right.
constructor.
exists n.
split.
constructor.
constructor.
exists (m*n).
split.
assumption.
rewrite <- mult_n_Sm.
rewrite plus_comm.
rewrite <- valid_Bnat_plus_nat_curry.
apply app_trivial_property.
constructor.
apply BBook_plus_nat_total.
Qed.

Theorem valid_Bnat_mult_nat: forall (m n: nat),
  (app (app Bnat_mult m (Bnat_mult_applicable m)) n (indirect_BBook_mult_nat_applicable m n))
= (mult m n).
Proof.
intros m n.
replace (app (app Bnat_mult m (Bnat_mult_applicable m)) n (indirect_BBook_mult_nat_applicable m n))
  with (app (BBook_mult_nat m) n (BBook_mult_nat_applicable m n)).
apply valid_Bnat_mult_nat_curry.
apply identifying_app.
replace (app Bnat_mult m (Bnat_mult_applicable m)) with (BBook_mult_nat m).
apply app_trivial_property.
apply identifying_app.
constructor.
Qed.

(* Exponentiation *)

Theorem Bnat_exp_applicable: forall (m: nat),
  In (partial_function (Full_set nat) (partial_function (Full_set nat) (Full_set nat))) Bnat_exp /\ In (domain Bnat_exp) m.
Proof.
intros.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
induction H.
split.
constructor.
generalize (BBook_exp_nat_total a); intros.
induction H; assumption.

intros.
inversion H; inversion H0.
reflexivity.

constructor; exists (BBook_exp_nat m).
constructor.
Qed.

Theorem BBook_exp_nat_applicable: forall (m n: nat),
  In (partial_function (Full_set nat) (Full_set nat)) (BBook_exp_nat m)
/\ In (domain (BBook_exp_nat m)) n.
Proof.
intros.
generalize (BBook_exp_nat_total m).
intros.
inversion H.
split; [ assumption | rewrite H1; constructor ].
Qed.

Theorem indirect_BBook_exp_nat_applicable: forall (m n: nat),
  In (partial_function (Full_set nat) (Full_set nat)) (app Bnat_exp m (Bnat_exp_applicable m))
/\ In (domain (app Bnat_exp m (Bnat_exp_applicable m))) n.
Proof.
intros.
replace (app Bnat_exp m (Bnat_exp_applicable m)) with (BBook_exp_nat m).
apply BBook_exp_nat_applicable; assumption.
apply identifying_app.
constructor.
Qed.

Theorem valid_Bnat_exp_nat_curry: forall (m n: nat),
  (app (BBook_exp_nat m) n (BBook_exp_nat_applicable m n))
= (exp m n).
Proof.
intros m n.
symmetry.
apply identifying_app.
induction n.
unfold BBook_exp_nat.
rewrite nat_f_lfp.
left.
simpl exp.
intuition.
constructor.
apply BBook_mult_nat_total.
unfold BBook_exp_nat.
rewrite nat_f_lfp.
right.
constructor.
exists n.
split.
constructor.
constructor.
exists (exp m n).
split.
assumption.
simpl exp.
rewrite <- valid_Bnat_mult_nat_curry.
apply app_trivial_property.
constructor.
apply BBook_mult_nat_total.
Qed.

Theorem valid_Bnat_exp_nat: forall (m n: nat),
  (app (app Bnat_exp m (Bnat_exp_applicable m)) n (indirect_BBook_exp_nat_applicable m n))
= (exp m n).
Proof.
intros m n.
replace (app (app Bnat_exp m (Bnat_exp_applicable m)) n (indirect_BBook_exp_nat_applicable m n))
  with (app (BBook_exp_nat m) n (BBook_exp_nat_applicable m n)).
apply valid_Bnat_exp_nat_curry.
apply identifying_app.
replace (app Bnat_exp m (Bnat_exp_applicable m)) with (BBook_exp_nat m).
apply app_trivial_property.
apply identifying_app.
constructor.
Qed.

(* Properties *)

Theorem BBplus_BBzero_r: forall (m: Ensemble BIG_type) (H:In BBook_N m),
  (app (app BB_plus m (BB_plus_applicable m H)) BBook_zero (indirect_BBook_plus_applicable m BBook_zero H BBook_zero_in_N))
  = m.
Proof.
intros m H.
assert (In BBook_N (app (app BB_plus m (BB_plus_applicable m H)) BBook_zero (indirect_BBook_plus_applicable m BBook_zero H BBook_zero_in_N))).
apply application_in_codomain.
apply valid_BBook_eq_r.
assumption.
assumption.
rewrite valid_BB_plus_nat.
rewrite <- nat_zero_BBook_zero.
ring.
Qed.

(*
Theorem BBplus_succ_r: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  (app
      (app BB_plus m (BB_plus_applicable m H))
      (app BBook_succ n (BBook_succ_applicable n H0))
      (indirect_BBook_plus_applicable m (app BBook_succ n (BBook_succ_applicable n H0)) H (BBook_succ_in_N n H0)))
  =
  (app BBook_succ
      (app
         (app BB_plus m (BB_plus_applicable m H))
         n
      (indirect_BBook_plus_applicable m n H H0))
  (BBook_succ_applicable
      (app
         (app BB_plus m (BB_plus_applicable m H))
         n
         (indirect_BBook_plus_applicable m n H H0))
    (application_in_codomain _ _ BBook_N BBook_N (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)))
 ).
Proof.
intros m n H H0.

Qed.
*)