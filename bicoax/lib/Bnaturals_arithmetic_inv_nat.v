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

Require Export Bnaturals_arithmetic_nat.

(* Subtraction *)

Definition above_set_nat (m: nat) := (Comprehension (fun n => m <= n)).

Theorem BBook_plus_nat_total_function_le: forall (m: nat),
  In (total_function (Full_set nat) (above_set_nat m)) (BBook_plus_nat m).
Proof.
intros m.
generalize (BBook_plus_nat_total m); intros.
constructor.
constructor.

constructor.
constructor.
red; intros.
induction x.
constructor; [ constructor | ].
do 3 red.
replace b with (a + m) in H0 |- *.
intuition.
inversion H.
inversion H1.
apply H5 with a.
rewrite plus_comm; rewrite <- valid_Bnat_plus_nat_curry.
apply app_trivial_property.
assumption.

induction H; induction H; assumption.

induction H; assumption.
Qed.

Theorem BBook_plus_nat_total_bijection_le: forall (m: nat),
  In (total_bijection (Full_set nat) (above_set_nat m)) (BBook_plus_nat m).
Proof.
intros m.
generalize (BBook_plus_nat_total_function_le m); intros.
constructor.
assumption.
constructor.
constructor.
induction H; assumption.
intros.
inversion H.
inversion H2.
assert (y = m + x).
apply H6 with x.
assumption.
rewrite <- valid_Bnat_plus_nat_curry; apply app_trivial_property.
assert (y = m + z).
apply H6 with z.
assumption.
rewrite <- valid_Bnat_plus_nat_curry; apply app_trivial_property.
apply plus_reg_l with m.
rewrite <- H8; rewrite <- H9; reflexivity.
constructor.
induction H; assumption.
intros.
do 3 (red in H0).
exists (y - m).
replace (y-m,y) with (y-m, m+(y-m)).
rewrite <- valid_Bnat_plus_nat_curry; apply app_trivial_property.
intuition.
Qed.


Section BBook_subtraction_nat.
Variable m: nat.

Definition BBook_minus_nat := (domain_restriction (inverse (BBook_plus_nat m)) (above_set_nat m)).

Theorem BBook_minus_nat_total: In (total_function (above_set_nat m) (Full_set nat)) BBook_minus_nat.
Proof.
generalize (BBook_plus_nat_total_bijection_le m); intros.
constructor.
constructor.

do 2 constructor.
red; intros.
induction x.
split.
inversion H0.
assumption.
constructor.

intros.
inversion H0; inversion H1.
inversion H4; inversion H8.
inversion H.
inversion H17.
inversion H19.
apply H23 with x; assumption.

unfold BBook_minus_nat.
rewrite Equality_laws_dom_06 with
  nat nat (above_set_nat m) (Full_set nat) (above_set_nat m) (inverse (BBook_plus_nat m)).
rewrite Equality_laws_dom_02 with
  nat nat (Full_set nat) (above_set_nat m) (BBook_plus_nat m).
rewrite Equality_laws_ran_01 with
   nat nat (Full_set nat) (above_set_nat m) (BBook_plus_nat m).
rewrite neutral_element_2.
reflexivity.
intuition.
induction H.
induction H.
induction H0.
assumption.
do 3 (induction H); assumption.
split; [ intuition | ].
apply Membership_laws_01.
do 3 (induction H); assumption.
Qed.

End BBook_subtraction_nat.

Definition Bnat_minus: Ensemble (nat * (Ensemble (nat * nat))) :=
   fun cpl => match cpl with | (m, invplus_m_n) => (BBook_minus_nat m) = invplus_m_n end.

(* Validity and properties of minus *)

Theorem Bnat_minus_applicable: forall (m: nat),
  In (partial_function (Full_set nat) (partial_function (Full_set nat) (Full_set nat))) Bnat_minus /\ In (domain Bnat_minus) m.
Proof.
intros m.
split.
constructor.

do 2 constructor.
red; intros.
induction x.
constructor.
constructor.
generalize (BBook_minus_nat_total a); intros.
inversion H.
inversion H0.
assert (Included (above_set_nat a) (Full_set nat) /\ Included (Full_set nat) (Full_set nat)).
split.
red; intros; constructor.
intuition.
apply (Monotonicity_laws_02 _ _ (Full_set nat) (Full_set nat) (above_set_nat a) (Full_set nat) H5).
assumption.

intros.
inversion H; inversion H0.
reflexivity.

constructor.
exists (BBook_minus_nat m).
constructor.
Qed.

Theorem BBook_minus_nat_applicable: forall (m n: nat), m <= n ->
  In (partial_function (Full_set nat) (Full_set nat)) (BBook_minus_nat m)
/\ In (domain (BBook_minus_nat m)) n.
Proof.
intros m n H.
split.
constructor.

do 2 constructor.
red; intros.
induction x; split; constructor.

intros.
generalize (BBook_minus_nat_total m); intros.
induction H2; induction H2.
apply H4 with x; assumption.

constructor.
exists (n - m).
constructor.
constructor.
replace (n - m, n) with (n - m, m + (n - m)).
rewrite <- valid_Bnat_plus_nat_curry; apply app_trivial_property.
intuition.

do 3 red; assumption.
Qed.

Theorem indirect_BBook_minus_nat_applicable: forall (m n: nat), m <= n ->
  In (partial_function (Full_set nat) (Full_set nat)) (app Bnat_minus m (Bnat_minus_applicable m))
/\ In (domain (app Bnat_minus m (Bnat_minus_applicable m))) n.
Proof.
intros m n H.
replace (app Bnat_minus m (Bnat_minus_applicable m)) with (BBook_minus_nat m).
apply BBook_minus_nat_applicable; assumption.
apply identifying_app.
constructor.
Qed.

Theorem valid_Bnat_minus_nat_curry: forall (m n: nat) (H: m <= n),
  (app (BBook_minus_nat m) n (BBook_minus_nat_applicable m n H))
= (minus n m).
Proof.
intros m n H.
symmetry; apply identifying_app.
constructor.
constructor.
replace (n - m, n) with (n - m, m + (n - m)).
rewrite <- valid_Bnat_plus_nat_curry; apply app_trivial_property.
intuition.
do 3 red; assumption.
Qed.

Theorem valid_Bnat_minus_nat: forall (m n: nat) (H: m <= n),
  (app (app Bnat_minus m (Bnat_minus_applicable m)) n (indirect_BBook_minus_nat_applicable m n H))
= (minus n m).
Proof.
intros m n H.
replace (app (app Bnat_minus m (Bnat_minus_applicable m)) n (indirect_BBook_minus_nat_applicable m n H))
  with (app (BBook_minus_nat m) n (BBook_minus_nat_applicable m n H)).
apply valid_Bnat_minus_nat_curry.
apply identifying_app.
replace (app Bnat_minus m (Bnat_minus_applicable m)) with (BBook_minus_nat m).
apply app_trivial_property.
apply identifying_app.
constructor.
Qed.

Definition Bnat_minus_bin (n m: nat) (H: m <= n) :=
  (app (app Bnat_minus m (Bnat_minus_applicable m)) n (indirect_BBook_minus_nat_applicable m n H)).

(*TODO: doesn't work ? : Hint Unfold Bnat_minus_bin. *)

Theorem BBook_plus_minus_nat_r: forall (m n: nat) (H: m <= n),
  n = Bnat_plus_bin m (Bnat_minus_bin n m H).
Proof.
intros m n H.
unfold Bnat_minus_bin.
rewrite valid_Bnat_minus_nat.
unfold Bnat_plus_bin.
rewrite valid_Bnat_plus_nat.
intuition.
Qed.

(* Division *)

(* Logarithm *)
