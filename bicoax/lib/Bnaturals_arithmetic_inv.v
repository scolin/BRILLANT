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

Require Export Bnaturals_arithmetic.

(* Subtraction *)

Theorem BBook_plus_le: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  BBook_le m (app (BBook_plus m) n (BBook_plus_applicable m n H H0)).
Proof.
intros m n H H0.
apply valid_BBook_le_r.
assumption.
apply application_in_codomain.
replace (app (BBook_plus m) n (BBook_plus_applicable m n H H0))
  with (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)).
rewrite valid_BB_plus_nat.
apply le_plus_l.
symmetry; apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Definition above_set (m: Ensemble BIG_type) := (Comprehension (fun n => In BBook_N n /\ BBook_le m n)).

Theorem BBook_plus_total_function_le: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  In (total_function BBook_N (above_set m)) (BBook_plus m).
Proof.
intros m H.
generalize (BBook_plus_total m H); intros.
inversion H0.
constructor; [ | assumption ].

constructor.
constructor.
constructor.
red; intros.
induction x.
assert (In BBook_N a).
rewrite <- H2; constructor; exists b; assumption.
assert (In BBook_N b).
repeat (induction H1).
generalize (H1 _ H4); intros.
inversion H7; assumption.
split.
assumption.
split; [ assumption | ].
replace b with (app (BBook_plus m) a (BBook_plus_applicable m a H H5)).
apply BBook_plus_le.
symmetry; apply identifying_app; assumption.
inversion H1.
assumption.
Qed.

(* TODO: try a "purely B" approach for the proof of this theorem *)
Theorem BBook_plus_total_bijection_le: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  In (total_bijection BBook_N (above_set m)) (BBook_plus m).
Proof.
intros m H.
generalize (BBook_plus_total_function_le m H); intros.
constructor.
assumption.
constructor.
constructor.
inversion H0; assumption.
intros.
assert (In BBook_N x /\ In BBook_N z /\ In BBook_N y).
generalize (BBook_plus_total m H); intros.
repeat (induction H3).
generalize (H3 _ H1); generalize (H3 _ H2); intros.
inversion H6; inversion H7; intuition.
decompose [and] H3.
apply valid_BBook_eq_r; [ assumption | assumption | ].
apply plus_reg_l with (nat_of_BBook_N m).
rewrite <- valid_BB_plus_nat with m z H H6.
rewrite <- valid_BB_plus_nat with m x H H4.
apply valid_BBook_eq_l.
apply application_in_codomain.
apply application_in_codomain.
assert (y = (app (BBook_plus m) x (BBook_plus_applicable m x H H4))).
apply identifying_app; assumption.
assert (y = (app (BBook_plus m) z (BBook_plus_applicable m z H H6))).
apply identifying_app; assumption.
replace (app (app BB_plus m (BB_plus_applicable m H)) x (indirect_BBook_plus_applicable m x H H4))
  with (app (BBook_plus m) x (BBook_plus_applicable m x H H4)).
replace (app (app BB_plus m (BB_plus_applicable m H)) z (indirect_BBook_plus_applicable m z H H6))
  with (app (BBook_plus m) z (BBook_plus_applicable m z H H6)).
rewrite <- H5; rewrite <- H8; reflexivity.
apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app; constructor; [ | assumption ]; constructor.
apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app; constructor; [ | assumption ]; constructor.
constructor.
inversion H0; assumption.
intros.
induction H1.
cut (exists x, exists H3:(In BBook_N x), y = BB_plus_bin m x H H3).
intros.
induction H3.
induction H3.
exists x.
rewrite H3.
replace (BB_plus_bin m x H x0) with (app (BBook_plus m) x (BBook_plus_applicable m x H x0)).
apply app_trivial_property.
unfold BB_plus_bin.
apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
cut (exists x, exists H3:(In BBook_N x), nat_of_BBook_N y = nat_of_BBook_N (BB_plus_bin m x H H3)).
intros.
induction H3; induction H3.
exists x; exists x0.
apply valid_BBook_eq_r.
assumption.
unfold BB_plus_bin; apply application_in_codomain.
assumption.
(* This might be considered cheating but, well, the homomorphisms have been established :-) *)
exists (BBook_N_of_nat ((nat_of_BBook_N y) - (nat_of_BBook_N m))).
assert (In BBook_N (BBook_N_of_nat ((nat_of_BBook_N y) - (nat_of_BBook_N m)))).
apply In_BBook_nat_coercion.
exists H3.
unfold BB_plus_bin; rewrite valid_BB_plus_nat.
rewrite nat_2coercions_identity.
apply le_plus_minus.
apply valid_BBook_le_l; assumption.
Qed.

Section BBook_subtraction.
Variable m: Ensemble BIG_type.
Variable m_in_BBook_N: In BBook_N m.

Definition BBook_minus := (domain_restriction (inverse (BBook_plus m)) (above_set m)).

Theorem BBook_minus_total: In (total_function (above_set m) BBook_N) BBook_minus.
Proof.
generalize (BBook_plus_total_bijection_le m m_in_BBook_N); intros.
unfold BBook_minus.
constructor.
constructor.
constructor.
constructor.
intros x H0.
inversion H0.
inversion H1.
repeat (induction H).
generalize (H _ H5); intros.
inversion H10; split; assumption.
intros.
inversion H0; inversion H1.
inversion H4; inversion H8.
inversion H.
inversion H17.
inversion H19.
apply H23 with x; assumption.
rewrite Equality_laws_dom_06 with
  (Ensemble BIG_type) (Ensemble BIG_type) (above_set m) BBook_N (above_set m) (inverse (BBook_plus m)).
rewrite Equality_laws_dom_02 with
  (Ensemble BIG_type) (Ensemble BIG_type) BBook_N (above_set m) (BBook_plus m).
rewrite Equality_laws_ran_01 with
  (Ensemble BIG_type) (Ensemble BIG_type) BBook_N (above_set m) (BBook_plus m).
rewrite neutral_element_2.
reflexivity.
intuition.
inversion H.
inversion H1; assumption.
inversion H.
inversion H0.
inversion H3.
assumption.
split.
intuition.
do 2 constructor.
intros x H0.
inversion H0.
repeat (induction H).
generalize (H _ H1); intros.
inversion H6; split; assumption.
Qed.

End BBook_subtraction.

Definition BB_minus_B: Ensemble (Ensemble BIG_type * (Ensemble (Ensemble BIG_type * Ensemble BIG_type))) :=
   fun cpl => match cpl with | (m, invplus_m_n) => (BBook_minus m) = invplus_m_n end.
Definition BB_minus := (domain_restriction BB_minus_B BBook_N).

(* Validity and properties of minus *)

Theorem BB_minus_applicable: forall (m: Ensemble BIG_type), In BBook_N m ->
  In (partial_function BBook_N (partial_function BBook_N BBook_N)) BB_minus /\ In (domain BB_minus) m.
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
generalize (BBook_minus_total a H4); intros.
do 4 (induction H6).
constructor.
do 2 constructor.
red; intros.
generalize (H6 _ H9).
intros.
induction x0.
inversion H10; induction H13; split; assumption.
assumption.

intros.
inversion H0; inversion H1.
inversion H4; inversion H8.
reflexivity.

constructor; exists (BBook_minus m).
constructor.
constructor.
assumption.
Qed.

Theorem BBook_minus_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n -> BBook_le m n ->
  In (partial_function BBook_N BBook_N) (BBook_minus m)
/\ In (domain (BBook_minus m)) n.
Proof.
intros.
generalize (BBook_minus_total m H); intros.
inversion H2.
split.
assert (Included (above_set m) BBook_N /\ Included BBook_N BBook_N).
split.
red; intros.
induction H6; assumption.
intuition.
apply (Monotonicity_laws_02 (Ensemble BIG_type) (Ensemble BIG_type) BBook_N BBook_N (above_set m) BBook_N H6 _ H3).
rewrite H4.
split; assumption.
Qed.

Theorem indirect_BBook_minus_applicable: forall (m n: Ensemble BIG_type) (H: In BBook_N m), In BBook_N n -> BBook_le m n ->
  In (partial_function BBook_N BBook_N) (app BB_minus m (BB_minus_applicable m H))
/\ In (domain (app BB_minus m (BB_minus_applicable m H))) n.
Proof.
intros.
replace (app BB_minus m (BB_minus_applicable m H)) with (BBook_minus m).
apply BBook_minus_applicable; assumption.
apply identifying_app.
unfold BB_minus.
constructor.
constructor.
assumption.
Qed.

(*
Theorem valid_BB_plus_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n),
  (nat_of_BBook_N (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)))
= (plus (nat_of_BBook_N m) (nat_of_BBook_N n)).

Theorem valid_BB_plus_BBook: forall (m n: nat),
  BBook_N_of_nat (plus m n) =
(app
  (app BB_plus (BBook_N_of_nat m) (BB_plus_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
   (BBook_N_of_nat n)
   (indirect_BBook_plus_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n)
)).

Definition BB_minus_in_N (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (application_in_codomain _ _ BBook_N BBook_N (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)).
Hint Unfold BB_plus_in_N.
Definition BB_plus_bin (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) :=
  (app (app BB_plus m (BB_plus_applicable m H)) n (indirect_BBook_plus_applicable m n H H0)).
Hint Unfold BB_plus_bin.
*)
