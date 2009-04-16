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
Require Import Bnaturals_recfuns.
Require Import Arith.
Require Import coq_missing_arith.

Open Local Scope nat_scope.

(**
  * nat version of arithmetic operations: definitions
  *)

Definition BBook_succ_nat (c: nat * nat) := match c with | (x,y) => y = (S x) end.

Theorem BBook_succ_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_succ_nat.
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

Theorem BBook_succ_nat_applicable: forall (n:nat),
  In (partial_function (Full_set nat) (Full_set nat)) BBook_succ_nat /\ In (domain BBook_succ_nat) n.
Proof.
intros n.
generalize BBook_succ_nat_total; intros.
inversion H.
split; [ assumption | rewrite H1; constructor ].
Qed.

Theorem BBook_succ_nat_nat_S: forall (n:nat),
  app BBook_succ_nat n (BBook_succ_nat_applicable n) = S n.
Proof.
intros n.
symmetry; apply identifying_app.
constructor.
Qed.

(**
  ** Addition
  *)

Section BBook_addition_nat.
(* a is m *)
(* a_in_s is (In (Full_set nat) m ) *)
(* g is BBook_succ_nat (see below) *)
(* g_total is the totality of BBook_succ_nat  (proved below) *)
Variable m: nat.

(**
  definition of plus(m), BBook: section 3.5.7, p.161, array 1, row 1
  *)
Definition BBook_plus_nat := nat_f nat (Full_set nat) m BBook_succ_nat.

Theorem BBook_plus_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_plus_nat.
Proof.
unfold BBook_plus_nat.
apply nat_f_is_total.
constructor.
apply BBook_succ_nat_total.
Qed.

End BBook_addition_nat.

(**
  ** Multiplication
  *)

Section BBook_multiplication_nat.
(* a is 0 *)
(* a_in_s is (In (Full_set nat) 0 ) *)
(* g is BBook_plus_nat *)
(* g_total is BBook_plus_nat_total *)
Variable m: nat.

(**
  definition of mult(m), BBook: section 3.5.7, p.161, array 1, row 2
  *)
Definition BBook_mult_nat := nat_f nat (Full_set nat) 0 (BBook_plus_nat m).

Theorem BBook_mult_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_mult_nat.
Proof.
unfold BBook_mult_nat.
apply nat_f_is_total.
constructor.
apply BBook_plus_nat_total.
Qed.

End BBook_multiplication_nat.

(**
  ** Exponentiation
  *)

Section BBook_exponentiation_nat.
(* a is 1 *)
(* a_in_s is (In (Full_set nat) 1 ) *)
(* g is BBook_mult_nat *)
(* g_total is BBook_mult_nat_total *)
Variable m: nat.

(**
  definition of exp(m), BBook: section 3.5.7, p.161, array 1, row 3
  *)
Definition BBook_exp_nat := nat_f nat (Full_set nat) 1 (BBook_mult_nat m).

Theorem BBook_exp_nat_total: In (total_function (Full_set nat) (Full_set nat)) BBook_exp_nat.
Proof.
unfold BBook_exp_nat.
apply nat_f_is_total.
constructor.
apply BBook_mult_nat_total.
Qed.

End BBook_exponentiation_nat.

(**
  relational definition of plus, BBook: section 3.5.7, p.161
  *)
Definition Bnat_plus: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, plus_m_n) => (BBook_plus_nat m) = plus_m_n end.

(**
  relational definition of mult, BBook: section 3.5.7, p.161
  *)
Definition Bnat_mult: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, mult_m_n) => (BBook_mult_nat m) = mult_m_n end.

(**
  relational definition of exp, BBook: section 3.5.7, p.161
  *)
Definition Bnat_exp: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, exp_m_n) => (BBook_exp_nat m) = exp_m_n end.


(**
  * nat version of arithmetic operations: validity
  *)

(**
  ** Addition
  *)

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
apply BBook_succ_nat_total.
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
apply BBook_succ_nat_total.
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

(**
  ** Multiplication
  *)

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

(**
  ** Exponentiation
  *)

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

Definition BBook_succ_nat_unary (m: nat) :=
  (app BBook_succ_nat m (BBook_succ_nat_applicable m)).
Hint Unfold BBook_succ_nat_unary.

(**
  definition of +, BBook: section 3.5.7, p.162, array 1, row 1
  *)
Definition Bnat_plus_bin (m n: nat) :=
  (app (app Bnat_plus m (Bnat_plus_applicable m )) n (indirect_BBook_plus_nat_applicable m n)).
Hint Unfold Bnat_plus_bin.

(**
  definition of *, BBook: section 3.5.7, p.162, array 1, row 2
  *)
Definition Bnat_mult_bin (m n: nat) :=
  (app (app Bnat_mult m (Bnat_mult_applicable m)) n (indirect_BBook_mult_nat_applicable m n)).
Hint Unfold Bnat_mult_bin.

(**
  definition of ^, BBook: section 3.5.7, p.162, array 1, row 3
  *)
Definition Bnat_exp_bin (m n: nat) :=
  (app (app Bnat_exp m (Bnat_exp_applicable m)) n (indirect_BBook_exp_nat_applicable m n)).
Hint Unfold Bnat_exp_bin.

(**
  Note/TODO: show that +,*,^ are total functions under the shape of
  BBook p.161 (should be easy with the previous theorems)
*)

(**
  * nat version of arithmetic operations: properties
  *)

(** m + 0 = 0, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_zero_r: forall (m: nat),
  Bnat_plus_bin m 0 = m.
Proof.
intros m.
unfold Bnat_plus_bin.
rewrite valid_Bnat_plus_nat.
ring.
Qed.

(** m + succ(n) = succ(m+n), BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_succ_r: forall (m n: nat),
  Bnat_plus_bin m (BBook_succ_nat_unary n) = BBook_succ_nat_unary (Bnat_plus_bin m n).
Proof.
intros m n.
unfold BBook_succ_nat_unary; unfold Bnat_plus_bin.
rewrite valid_Bnat_plus_nat.
rewrite BBook_succ_nat_nat_S.
rewrite BBook_succ_nat_nat_S.
rewrite valid_Bnat_plus_nat.
ring.
Qed.

(** m * 0 = 0, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_zero_r: forall (m: nat),
  Bnat_mult_bin m 0 = 0.
Proof.
intros m.
unfold Bnat_mult_bin.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** m * succ(n) = m + ( m * n ), BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_succ_r: forall (m n: nat),
  Bnat_mult_bin m (BBook_succ_nat_unary n) = Bnat_plus_bin m (Bnat_mult_bin m n).
Proof.
intros m n.
unfold BBook_succ_nat_unary, Bnat_mult_bin, Bnat_plus_bin.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_plus_nat.
rewrite BBook_succ_nat_nat_S.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** m + 1 = succ(m), BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_one_r: forall (m: nat),
  Bnat_plus_bin m 1 = BBook_succ_nat_unary m.
Proof.
intros m.
unfold Bnat_plus_bin, BBook_succ_nat_unary.
rewrite valid_Bnat_plus_nat.
rewrite BBook_succ_nat_nat_S.
ring.
Qed.

(** 1 + m = succ(m), BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_one_l: forall (m: nat),
  Bnat_plus_bin 1 m = BBook_succ_nat_unary m.
Proof.
intros m.
unfold Bnat_plus_bin, BBook_succ_nat_unary.
rewrite valid_Bnat_plus_nat.
rewrite BBook_succ_nat_nat_S.
ring.
Qed.

(** 0 + m = m, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_zero_l: forall (m: nat),
  Bnat_plus_bin 0 m = m.
Proof.
intros m.
unfold Bnat_plus_bin.
rewrite valid_Bnat_plus_nat.
ring.
Qed.

(** m + n = n + m, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_commutative: forall (m n: nat),
  Bnat_plus_bin m n = Bnat_plus_bin n m.
Proof.
intros m n.
unfold Bnat_plus_bin.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_plus_nat.
ring.
Qed.

(** m + ( n + p ) = ( m + n ) + p, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatplus_associative: forall (m n p: nat),
  Bnat_plus_bin m (Bnat_plus_bin n p) = Bnat_plus_bin (Bnat_plus_bin m n) p.
Proof.
intros m n p.
unfold Bnat_plus_bin.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_plus_nat.
ring.
Qed.

(** 0 * m = 0, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_zero_l: forall (m: nat),
  Bnat_mult_bin 0 m = 0.
Proof.
intros m.
unfold Bnat_mult_bin.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** m * 1 = m, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_one_r: forall (m: nat),
  Bnat_mult_bin m 1 = m.
Proof.
intros m.
unfold Bnat_mult_bin, BBook_succ_nat_unary.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** 1 * m = m, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_one_l: forall (m: nat),
  Bnat_mult_bin 1 m = m.
Proof.
intros m.
unfold Bnat_mult_bin, BBook_succ_nat_unary.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** m * n = n * m, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_commutative: forall (m n: nat),
  Bnat_mult_bin m n = Bnat_mult_bin n m.
Proof.
intros m n.
unfold Bnat_mult_bin.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** m * ( n * p ) = ( m * n ) * p, BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_associative: forall (m n p: nat),
  Bnat_mult_bin m (Bnat_mult_bin n p) = Bnat_mult_bin (Bnat_mult_bin m n) p.
Proof.
intros m n p.
unfold Bnat_mult_bin.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** m * ( n + p ) = ( m * n ) + ( m * p ), BBook: section 3.5.7, p.162, array 2 *)
Theorem Bnatmult_distributive: forall (m n p: nat),
  Bnat_mult_bin m (Bnat_plus_bin n p) = Bnat_plus_bin (Bnat_mult_bin m n) (Bnat_mult_bin m p).
Proof.
intros m n p.
unfold Bnat_mult_bin, Bnat_plus_bin.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_mult_nat.
ring.
Qed.

(** n <> 0 -> 0^n = 0, BBook: section 3.5.7, p.163, array 1 *)
Theorem Bnatexp_zero_l: forall (m: nat), 0 < m ->
  Bnat_exp_bin 0 m = 0.
Proof.
intros m H.
unfold Bnat_exp_bin.
rewrite valid_Bnat_exp_nat.
apply exp_0_l.
assumption.
Qed.

(** 1^m = 1, BBook: section 3.5.7, p.163, array 1 *)
Theorem Bnatexp_one_l: forall (m: nat),
  Bnat_exp_bin 1 m = 1.
Proof.
intros m.
unfold Bnat_exp_bin.
rewrite valid_Bnat_exp_nat.
apply exp_1_l.
Qed.

(** m^1 = m, BBook: section 3.5.7, p.163, array 1 *)
Theorem Bnatexp_one_r: forall (m: nat),
  Bnat_exp_bin m 1 = m.
Proof.
intros m.
unfold Bnat_exp_bin, BBook_succ_nat_unary.
rewrite valid_Bnat_exp_nat.
apply exp_1_r.
Qed.

(** m^( n + p ) = m^n * m^p, BBook: section 3.5.7, p.163, array 1 *)
Theorem Bnatexp_distributive_l: forall (m n p: nat),
  Bnat_exp_bin m (Bnat_plus_bin n p) = Bnat_mult_bin (Bnat_exp_bin m n) (Bnat_exp_bin m p).
Proof.
intros m n p.
unfold Bnat_exp_bin, Bnat_mult_bin, Bnat_plus_bin.
rewrite valid_Bnat_exp_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_plus_nat.
rewrite valid_Bnat_exp_nat.
rewrite valid_Bnat_exp_nat.
apply exp_plus_distr_l.
Qed.


(** m^( n * p ) = (m^n)^p, BBook: section 3.5.7, p.163, array 1 *)
Theorem Bnatexp_assoc: forall (m n p: nat),
  Bnat_exp_bin m (Bnat_mult_bin n p) = Bnat_exp_bin (Bnat_exp_bin m n) p.
Proof.
intros m n p.
unfold Bnat_exp_bin, Bnat_mult_bin.
rewrite valid_Bnat_exp_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_exp_nat.
rewrite valid_Bnat_exp_nat.
apply exp_assoc.
Qed.

(** ( m * n )^p = m^p * n^p, BBook: section 3.5.7, p.163, array 1 *)
Theorem Bnatexp_distributive_r: forall (m n p: nat),
  Bnat_exp_bin (Bnat_mult_bin m n) p = Bnat_mult_bin (Bnat_exp_bin m p) (Bnat_exp_bin n p).
Proof.
intros m n p.
unfold Bnat_exp_bin, Bnat_mult_bin.
rewrite valid_Bnat_exp_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_mult_nat.
rewrite valid_Bnat_exp_nat.
rewrite valid_Bnat_exp_nat.
apply exp_mult_distr_r.
Qed.
