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


(* Validity of the Coq definitions wrt the above definitions *)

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

