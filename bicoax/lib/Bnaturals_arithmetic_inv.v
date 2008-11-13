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

Theorem BBook_plus_total_function_le: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  In (total_function BBook_N (Comprehension (fun n => In BBook_N n /\ BBook_le m n))) (BBook_plus m).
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

Theorem BBook_plus_total_bijection_le: forall (m: Ensemble BIG_type) (H: In BBook_N m),
  In (total_bijection BBook_N (Comprehension (fun n => In BBook_N n /\ BBook_le m n))) (BBook_plus m).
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