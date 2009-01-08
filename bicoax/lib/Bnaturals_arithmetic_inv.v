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
Require Export Bnaturals_min.
Require Export Euclid.
Require Export coq_missing_arith.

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


Theorem valid_BB_minus_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: BBook_le m n),
  (nat_of_BBook_N (app (app BB_minus m (BB_minus_applicable m H)) n (indirect_BBook_minus_applicable m n H H0 H1)))
= (minus (nat_of_BBook_N n) (nat_of_BBook_N m)).
Proof.
intros m n H H0 H1.
replace (nat_of_BBook_N
  (app (app BB_minus m (BB_minus_applicable m H)) n (indirect_BBook_minus_applicable m n H H0 H1)))
with (nat_of_BBook_N (app (BBook_minus m) n (BBook_minus_applicable m n H H0 H1))).
symmetry.
apply valid_nat_eq_r.
rewrite BBook_N_2coercions_identity.
apply identifying_app.
constructor.
constructor.
replace ((BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m), n))
  with ((BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m),
    app (BBook_plus m)
       (BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m))
       (BBook_plus_applicable m (BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m)) H (In_BBook_nat_coercion (nat_of_BBook_N n - nat_of_BBook_N m))))
    ).
apply app_trivial_property.
apply injective_projections.
simpl; reflexivity.
simpl.
replace (app (BBook_plus m) (BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m))
  (BBook_plus_applicable m
     (BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m)) H
     (In_BBook_nat_coercion (nat_of_BBook_N n - nat_of_BBook_N m))))
 with (BB_plus_bin m (BBook_N_of_nat (nat_of_BBook_N n - nat_of_BBook_N m)) H (In_BBook_nat_coercion (nat_of_BBook_N n - nat_of_BBook_N m))).
unfold BB_plus_bin.
apply valid_BBook_eq_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_plus_nat.
rewrite nat_2coercions_identity.
apply le_plus_minus_r.
apply valid_nat_le_r.
rewrite BBook_N_2coercions_identity.
rewrite BBook_N_2coercions_identity.
assumption.
assumption.
assumption.
unfold BB_plus_bin.
symmetry; apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app.
constructor; [ constructor | assumption ].
split; assumption.
apply application_in_codomain.
apply valid_BBook_eq_l.
apply application_in_codomain.
apply application_in_codomain.
apply identifying_app.
replace (app BB_minus m (BB_minus_applicable m H)) with (BBook_minus m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BB_minus_BBook: forall (m n: nat) (H: m <= n),
  BBook_N_of_nat (minus n m) =
(app
  (app BB_minus (BBook_N_of_nat m) (BB_minus_applicable (BBook_N_of_nat m) (In_BBook_nat_coercion m)))
   (BBook_N_of_nat n)
   (indirect_BBook_minus_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n) (valid_nat_le_l m n H)
)).
Proof.
intros m n H.
apply valid_BBook_eq_r.
apply In_BBook_nat_coercion.
apply application_in_codomain.
rewrite valid_BB_minus_nat.
do 3 (rewrite  nat_2coercions_identity).
reflexivity.
Qed.


Definition BB_minus_in_N (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) (H1: BBook_le m n) :=
  (application_in_codomain _ _ BBook_N BBook_N (app BB_minus m (BB_minus_applicable m H)) n (indirect_BBook_minus_applicable m n H H0 H1)).
Hint Unfold BB_minus_in_N.
(* Note: beware, now the order of the parameters is the "natural" order for subtraction *)
Definition BB_minus_bin (n m: Ensemble BIG_type) (H:In BBook_N n) (H0:In BBook_N m) (H1: BBook_le m n) :=
  (app (app BB_minus m (BB_minus_applicable m H0)) n (indirect_BBook_minus_applicable m n H0 H H1)).
Hint Unfold BB_minus_bin.

Theorem BBook_plus_minus_r: forall (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) (H1: BBook_le m n),
  n = BB_plus_bin m (BB_minus_bin n m H0 H H1) H (BB_minus_in_N m n H H0 H1).
Proof.
intros m n H H0 H1.
unfold BB_plus_bin.
apply valid_BBook_eq_r.
assumption.
apply application_in_codomain.
rewrite valid_BB_plus_nat.
unfold BB_minus_bin.
rewrite valid_BB_minus_nat.
apply le_plus_minus.
apply valid_nat_le_r.
rewrite BBook_N_2coercions_identity.
rewrite BBook_N_2coercions_identity.
assumption.
assumption.
assumption.
Qed.

(* The BBook version of the proof, to check it *)
Theorem BBook_plus_minus_r2: forall (m n: Ensemble BIG_type) (H:In BBook_N m) (H0:In BBook_N n) (H1: BBook_le m n),
  n = BB_plus_bin m (BB_minus_bin n m H0 H H1) H (BB_minus_in_N m n H H0 H1).
Proof.
intros m n H H0 H1.
unfold BB_plus_bin.
replace (app (app BB_plus m (BB_plus_applicable m H)) (BB_minus_bin n m H0 H H1)
  (indirect_BBook_plus_applicable m (BB_minus_bin n m H0 H H1) H
     (BB_minus_in_N m n H H0 H1)))
  with (app (BBook_plus m) (BB_minus_bin n m H0 H H1) (BBook_plus_applicable m (BB_minus_bin n m H0 H H1) H (BB_minus_in_N m n H H0 H1))).
apply identifying_app.
unfold BB_minus_bin.
cut (In (inverse (BBook_plus m)) (n, (app (app BB_minus m (BB_minus_applicable m H)) n (indirect_BBook_minus_applicable m n H H0 H1)))).
intros.
inversion H2; assumption.
replace (app (app BB_minus m (BB_minus_applicable m H)) n (indirect_BBook_minus_applicable m n H H0 H1))
  with (app (BBook_minus m) n (BBook_minus_applicable m n H H0 H1)).
assert (Included (BBook_minus m) (inverse (BBook_plus m))).
red; intros.
induction H2; assumption.
apply H2; apply app_trivial_property.
apply identifying_app.
replace (app BB_minus m (BB_minus_applicable m H)) with (BBook_minus m).
apply app_trivial_property.
apply identifying_app.
constructor; [ constructor | assumption ].
apply identifying_app.
replace (app BB_plus m (BB_plus_applicable m H)) with (BBook_plus m).
apply app_trivial_property.
apply identifying_app.
constructor; [ constructor | assumption ].
Qed.

(* Division *)

Definition BBook_div_bin (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m) :=
  BBook_min (Comprehension (fun x =>
         exists H1:(In BBook_N x), BBook_lt n (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x H1)) (proj1 H0) (BBook_succ_in_N x H1)))
  ).

Theorem defining_set_of_div_not_empty: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  (Comprehension (fun x =>
         exists H1:(In BBook_N x), BBook_lt n (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x H1)) (proj1 H0) (BBook_succ_in_N x H1)))
  ) <> (Empty_set (Ensemble BIG_type)).
Proof.
intros n m H H0.
simpl.
apply (Inhabited_not_empty _ (Comprehension (fun x =>
         exists H1:(In BBook_N x), BBook_lt n (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x H1)) (proj1 H0) (BBook_succ_in_N x H1)))
  )).
pattern n.
apply BBook_principle_of_mathematical_induction.
apply Inhabited_intro with BBook_zero.
exists BBook_zero_in_N.
rewrite BBmult_one_r.
split.
induction H0.
intros H2; apply H1.
rewrite H2; intuition.
unfold BBook_zero; rewrite empty_set_1; intuition.
intros.
induction H2.
induction H2.
apply Inhabited_intro with (app BBook_succ x (BBook_succ_applicable x x0)).
exists (BBook_succ_in_N x x0).
(* SC: Once again I cheat by using Coq naturals, but at least one gets the idea of the proof more easily *)
apply valid_BBook_lt_r.
apply BBook_succ_in_N.
unfold BB_mult_bin; apply application_in_codomain.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
unfold BB_mult_bin.
rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
assert (In BBook_N  (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x x0))
          (proj1 H0) (BBook_succ_in_N x x0))).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H1 H3 H2); intros.
unfold BB_mult_bin in H4.
rewrite valid_BB_mult_nat in H4.
rewrite BBook_succ_nat_S in H4.
rewrite nat_2coercions_identity in H4.
assert (0 < nat_of_BBook_N m).
apply valid_nat_lt_r.
rewrite <- BBook_zero_nat_zero.
rewrite BBook_N_2coercions_identity.
split.
inversion H0.
intros H7; apply H6; intuition.
unfold BBook_zero; rewrite empty_set_1; red; intros; contradiction.
inversion H0; assumption.
apply lt_le_trans with (S (nat_of_BBook_N m * S (nat_of_BBook_N x))).
apply lt_n_S; assumption.
rewrite <- mult_n_Sm.
rewrite <- mult_n_Sm.
rewrite mult_n_Sm.
(* note: here the omega tactic finally works. I don't use it to avoid too much dependencies... *)
replace (S (nat_of_BBook_N m * S (nat_of_BBook_N x))) with
  (nat_of_BBook_N m * S (nat_of_BBook_N x) + 1).
apply plus_le_compat.
intuition.
intuition.
ring.
assumption.
Qed.

Theorem BBook_div_bin_in_N: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  In BBook_N (BBook_div_bin n m H H0).
Proof.
intros n m H H0.
unfold BBook_div_bin.
apply In_BBook_N_BBook_min.
split.
constructor.
red; intros.
induction H1; assumption.
intros H1.
inversion H1.
symmetry in H3; generalize H3.
apply defining_set_of_div_not_empty; assumption.
Qed.

(* (2) n < m * succ(q)
    or n < m * succ(n/m) *)
Theorem BBook_div_property_2: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  BBook_lt n
  (BB_mult_bin
    m
    (app BBook_succ (BBook_div_bin n m H H0) (BBook_succ_applicable (BBook_div_bin n m H H0) (BBook_div_bin_in_N n m H H0)))
    (proj1 H0)
    (BBook_succ_in_N (BBook_div_bin n m H H0) (BBook_div_bin_in_N n m H H0))
  )
.
Proof.
intros n m H H0.
assert (In (Comprehension (fun x =>
         exists H1:(In BBook_N x), BBook_lt n (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x H1)) (proj1 H0) (BBook_succ_in_N x H1))))
  (BBook_div_bin n m H H0)).
unfold BBook_div_bin.
apply BBook_min_in_its_argument.
split.
constructor.
red; intros.
induction H1; assumption.
generalize (defining_set_of_div_not_empty n m H H0); intros.
intros H2; apply H1.
inversion H2; reflexivity.
induction H1.
(* SC: "cheating" by using nat terms rather than the more cumbersome BBook_N terms *)
apply valid_BBook_lt_r.
assumption.
unfold BB_mult_bin; apply application_in_codomain.
unfold BB_mult_bin.
rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
assert (In BBook_N
 (BB_mult_bin m
          (app BBook_succ (BBook_div_bin n m H H0)
             (BBook_succ_applicable (BBook_div_bin n m H H0) x)) (proj1 H0)
          (BBook_succ_in_N (BBook_div_bin n m H H0) x))
).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H H2 H1); intros.
unfold BB_mult_bin in H3.
rewrite valid_BB_mult_nat in H3.
rewrite BBook_succ_nat_S in H3.
rewrite nat_2coercions_identity in H3.
assumption.
Qed.

(* (1) m*q <= n
    or m * (n/m) <= n
*)
Theorem BBook_div_property_1: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  BBook_le
  (BB_mult_bin
    m
    (BBook_div_bin n m H H0)
    (proj1 H0)
    (BBook_div_bin_in_N n m H H0)
  )
    n.
Proof.
intros n m H H0.
assert ((BBook_div_bin n m H H0) = BBook_zero \/ (BBook_div_bin n m H H0) <> BBook_zero).
apply classic.
induction H1.
unfold BB_mult_bin.
apply valid_BBook_le_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_mult_nat.
rewrite H1.
rewrite <- nat_zero_BBook_zero.
replace (nat_of_BBook_N m * 0) with 0.
intuition.
ring.
unfold BB_mult_bin.
apply valid_BBook_le_r.
apply application_in_codomain.
assumption.
rewrite valid_BB_mult_nat.
assert (In BBook_N1 (BBook_div_bin n m H H0)).
split.
apply BBook_div_bin_in_N.
intros H2; apply H1.
inversion H2; reflexivity.
replace (nat_of_BBook_N (BBook_div_bin n m H H0)) with
  (nat_of_BBook_N
     (app BBook_succ
         (app BBook_pred (BBook_div_bin n m H H0) (BBook_pred_applicable (BBook_div_bin n m H H0) H2))
         (BBook_succ_applicable
             (app BBook_pred (BBook_div_bin n m H H0) (BBook_pred_applicable (BBook_div_bin n m H H0) H2))
             (BBook_pred_in_N (BBook_div_bin n m H H0) H2)
         )
     )
  ).
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite valid_BBook_pred.
rewrite nat_2coercions_identity.
cut (pred (nat_of_BBook_N (BBook_div_bin n m H H0)) < (nat_of_BBook_N (BBook_div_bin n m H H0))).
generalize (pred (nat_of_BBook_N (BBook_div_bin n m H H0))).
intros x.
apply (proj2 (contraposition_1 (x < nat_of_BBook_N (BBook_div_bin n m H H0))
  (nat_of_BBook_N m * S x <= nat_of_BBook_N n)
)).
intros.
apply le_not_lt.
generalize (not_le _ _ H3); intros.
unfold BBook_div_bin.
apply valid_nat_le_r.
rewrite BBook_N_2coercions_identity.
apply BBook_min_is_minimal.
split.
constructor; red; intros.
induction H5; assumption.
intros H5.
inversion H5.
symmetry in H7; generalize H7.
apply defining_set_of_div_not_empty; assumption.
do 2 red.
exists (In_BBook_nat_coercion x).
apply valid_BBook_lt_r.
assumption.
unfold BB_mult_bin; apply application_in_codomain.
unfold BB_mult_bin; rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite nat_2coercions_identity.
intuition.
apply In_BBook_N_BBook_min.
(* TODO: theorem BBook_div_bin in Power_set1 N (copy/paste of above) *)
split.
constructor; red; intros.
induction H5; assumption.
intros H5.
inversion H5.
symmetry in H7; generalize H7.
apply defining_set_of_div_not_empty; assumption.
apply lt_pred_n_n.
apply neq_O_lt.
intros H3; apply H1.
apply valid_BBook_eq_r.
apply BBook_div_bin_in_N.
apply BBook_zero_in_N.
rewrite <- nat_zero_BBook_zero.
rewrite H3; reflexivity.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite valid_BBook_pred.
rewrite nat_2coercions_identity.
rewrite <- S_pred with (nat_of_BBook_N (BBook_div_bin n m H H0)) 0.
reflexivity.
apply neq_O_lt.
intros H3; apply H1.
apply valid_BBook_eq_r.
apply BBook_div_bin_in_N.
apply BBook_zero_in_N.
rewrite <- nat_zero_BBook_zero.
rewrite H3; reflexivity.
Qed.

Theorem greatest_lower_multiple_in_N: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  In BBook_N (BB_mult_bin m (BBook_div_bin n m H H0) (proj1 H0) (BBook_div_bin_in_N n m H H0)).
Proof.
intros n m H H0.
unfold BB_mult_bin; apply application_in_codomain.
Qed.

Definition BBook_mod_bin (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m) :=
  app
    (BBook_minus (BB_mult_bin m (BBook_div_bin n m H H0) (proj1 H0) (BBook_div_bin_in_N n m H H0)))
    n
    (BBook_minus_applicable
        (BB_mult_bin m (BBook_div_bin n m H H0) (proj1 H0) (BBook_div_bin_in_N n m H H0))
        n
        (greatest_lower_multiple_in_N n m H H0)
        H
        (BBook_div_property_1 n m H H0)
    ).

(* The following theorem is implicitly true by definition, but it does not hurt to express it.
  Moreover it might be needed for to/from nat homomorphisms *)
Theorem BBook_mod_bin_in_N: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  In BBook_N (BBook_mod_bin n m H H0).
Proof.
intros n m H H0.
unfold BBook_mod_bin; apply application_in_codomain.
Qed.

Theorem positive_nat_coercion: forall (n: Ensemble BIG_type), In BBook_N1 n ->
  nat_of_BBook_N n > 0.
Proof.
intros n H.
induction H.
apply not_le.
intros H1; apply H0.
inversion H1.
generalize (valid_nat_eq_l _ _ H3); intros.
rewrite BBook_N_2coercions_identity in H2.
rewrite <- BBook_zero_nat_zero in H2.
rewrite H2; intuition.
assumption.
Qed.

(* TODO: move these in coq_missing_arith *)

Definition is_euclidian_division (n m q r: nat) := n = q * m + r /\ m > r.

Theorem unique_quotient: forall (n m q1 r1 q2 r2: nat),
  is_euclidian_division n m q1 r1 ->
  is_euclidian_division n m q2 r2 ->
  q1 = q2.
Proof.
intros n m q1 r1 q2 r2 H H0.
induction H; induction H0.
assert (q1 <= q2 \/ q2 < q1); [ apply le_or_lt | ].
induction H3.
assert (q2 <= q1 \/ q1 < q2); [ apply le_or_lt | ].
induction H4.
intuition.
absurd (m > r1) ; [ apply le_not_gt | assumption ].
apply plus_le_reg_l with (q1 * m).
rewrite <- H; rewrite H0.
apply le_trans with (q2 * m + 0).
replace (q1 * m + m) with (S q1 * m).
replace (q2 * m + 0) with (q2 * m).
apply mult_le_compat_r.
apply lt_le_S; assumption.
intuition.
replace (q1 * m) with (m * q1).
rewrite mult_n_Sm.
rewrite mult_comm; reflexivity.
rewrite mult_comm; reflexivity.
intuition.
absurd (m > r2) ; [ apply le_not_gt | assumption ].
apply plus_le_reg_l with (q2 * m).
rewrite <- H0; rewrite H.
apply le_trans with (q1 * m + 0).
replace (q2 * m + m) with (S q2 * m).
replace (q1 * m + 0) with (q1 * m).
apply mult_le_compat_r.
apply lt_le_S; assumption.
intuition.
replace (q2 * m) with (m * q2).
rewrite mult_n_Sm.
rewrite mult_comm; reflexivity.
rewrite mult_comm; reflexivity.
intuition.
Qed.

Theorem unique_modulo: forall (n m q1 r1 q2 r2: nat),
  is_euclidian_division n m q1 r1 ->
  is_euclidian_division n m q2 r2 ->
  r1 = r2.
Proof.
intros n m q1 r1 q2 r2 H H0.
generalize (unique_quotient n m q1 r1 q2 r2 H H0); intros.
induction H; induction H0.
apply plus_reg_l with (q2 * m).
replace (q2 * m + r1) with (q1 * m + r1).
rewrite <- H; rewrite <- H0; reflexivity.
rewrite H1; reflexivity.
Qed.

Theorem exact_euclidian_division: forall (m q r: nat), m > r -> is_euclidian_division (q * m + r) m q r.
Proof.
intros m q r H.
split; [ reflexivity | assumption ].
Qed.

Theorem explicit_euclidian: forall (m q r q0 r0: nat),
  m > r ->
  is_euclidian_division (q * m + r) m q0 r0 ->
  q = q0 /\ r = r0.
Proof.
intros m q r q0 r0 H H0.
generalize (exact_euclidian_division m q r H); intros.
split.
apply unique_quotient with (q*m+r) m r r0.
apply exact_euclidian_division; assumption.
assumption.
apply unique_modulo with (q*m+r) m q q0.
apply exact_euclidian_division; assumption.
assumption.
Qed.

Theorem sigma_euclid: forall (n m: nat) (H: m > 0),
  is_euclidian_division n m (proj1_sig (quotient m H n)) (proj1_sig (modulo m H n)).
Proof.
intros n m H.
assert (exists r : nat, n = (proj1_sig (quotient m H n)) * m + r /\ m > r).
apply  (proj2_sig (quotient m H n)).
assert (exists q : nat, n = q * m + (proj1_sig (modulo m H n)) /\ m > (proj1_sig (modulo m H n))).
apply  (proj2_sig (modulo m H n)).
do 2 (induction H0).
do 2 (induction H1).
split.
assert (is_euclidian_division n m (proj1_sig (quotient m H n)) x).
split; assumption.
assert (is_euclidian_division n m x0 (proj1_sig (modulo m H n))).
split; assumption.
assert ((proj1_sig (quotient m H n)) = x0).
apply unique_quotient with n m x (proj1_sig (modulo m H n)); assumption.
rewrite H6; assumption.
assumption.
Qed.

Theorem multiples_higher_than_quotient_over_divided_value: forall (n m: nat) (H: m > 0),
  n < m * (S (proj1_sig (quotient m H n))).
Proof.
intros n m H.
generalize (sigma_euclid n m H); intros.
induction H0.
assert (proj1_sig (quotient m H n) * m + proj1_sig (modulo m H n) < m * S (proj1_sig (quotient m H n))).
rewrite <- mult_n_Sm.
rewrite mult_comm.
apply plus_lt_compat_l.
intuition.
rewrite <- H0 in H2; assumption.
Qed.

Theorem quotient_has_min_multiple_property: forall (n m: nat) (H: m > 0),
  (forall (p: nat), n < m * (S p) -> (proj1_sig (quotient m H n)) <= p).
Proof.
intros n m H p H0.
case (le_or_lt p (proj1_sig (quotient m H n))); intros H1.
case (le_lt_or_eq _ _ H1); intros H2; auto.
absurd (m * (proj1_sig (quotient m H n)) <= n).
apply lt_not_le.
apply lt_le_trans with (m * S p); [ assumption | ].
apply mult_le_compat_l.
apply lt_le_S; assumption.
generalize (sigma_euclid n m H); intros.
induction H3.
assert (m * proj1_sig (quotient m H n) <= proj1_sig (quotient m H n) * m + proj1_sig (modulo m H n)).
rewrite mult_comm.
apply le_plus_l.
rewrite <- H3 in H5; assumption.
rewrite H2; intuition.
intuition.
Qed.

Theorem min_multiple_is_quotient: forall (n m q: nat) (H: m > 0),
  n < m * (S q) ->
  (forall (p: nat), n < m * (S p) -> q <= p) ->
  q = (proj1_sig (quotient m H n)).
Proof.
intros n m q H H0 H1.
apply le_antisym.
apply H1.
apply multiples_higher_than_quotient_over_divided_value.
apply quotient_has_min_multiple_property.
assumption.
Qed.

Theorem valid_BBook_div_bin_div_nat: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  nat_of_BBook_N (BBook_div_bin n m H H0) =
  proj1_sig (quotient (nat_of_BBook_N m) (positive_nat_coercion m H0) (nat_of_BBook_N n)).
Proof.
intros n m H H0.
unfold BBook_div_bin.
rewrite valid_BBook_min.
rewrite nat_2coercions_identity.
unfold Bmin; apply iota_ind.
intros.
induction H1.
induction H1.
induction H1.
induction H1.
apply H2.
split.
do 2 red.
induction H1.
exists x.
split.
do 2 red.
exists x0.
apply valid_BBook_lt_r.
assumption.
unfold BB_mult_bin; apply application_in_codomain.
unfold BB_mult_bin; rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
assert (In BBook_N (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x x0)) (proj1 H0) (BBook_succ_in_N x x0))).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H H5 H1); intros.
unfold BB_mult_bin in H6; rewrite valid_BB_mult_nat in H6.
rewrite BBook_succ_nat_S in H6.
rewrite nat_2coercions_identity in H6.
assumption.
symmetry; apply min_multiple_is_quotient.
assert (In BBook_N (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x x0)) (proj1 H0) (BBook_succ_in_N x x0))).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H H5 H1); intros.
unfold BB_mult_bin in H6; rewrite valid_BB_mult_nat in H6.
rewrite BBook_succ_nat_S in H6.
rewrite nat_2coercions_identity in H6.
assumption.
intros.
rewrite <- H4.
apply H3.
do 2 red.
exists (BBook_N_of_nat p).
split.
do 2 red.
exists (In_BBook_nat_coercion p).
apply valid_BBook_lt_r.
assumption.
unfold BB_mult_bin; apply application_in_codomain.
unfold BB_mult_bin; rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite nat_2coercions_identity.
assumption.
(* TODO: hmmm, to many repetitive steps, something is weird *)
rewrite nat_2coercions_identity; reflexivity.
intros.
apply quotient_has_min_multiple_property.
induction H5.
induction H5.
induction H5.
assert (In BBook_N (BB_mult_bin m (app BBook_succ x0 (BBook_succ_applicable x0 x1)) (proj1 H0) (BBook_succ_in_N x0 x1))).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H H7 H5); intros.
unfold BB_mult_bin in H8; rewrite valid_BB_mult_nat in H8.
rewrite BBook_succ_nat_S in H8.
rewrite nat_2coercions_identity in H8.
rewrite <- H6 in H8; assumption.
(* Now unique existence of the quotient *)
exists (proj1_sig (quotient (nat_of_BBook_N m) (positive_nat_coercion m H0) (nat_of_BBook_N n))).
split.
split.
do 2 red.
exists (BBook_N_of_nat (proj1_sig (quotient (nat_of_BBook_N m) (positive_nat_coercion m H0) (nat_of_BBook_N n)))).
split.
do 2 red.
exists (In_BBook_nat_coercion (proj1_sig (quotient (nat_of_BBook_N m) (positive_nat_coercion m H0) (nat_of_BBook_N n)))).
apply valid_BBook_lt_r.
assumption.
unfold BB_mult_bin; apply application_in_codomain.
unfold BB_mult_bin; rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite nat_2coercions_identity.
apply multiples_higher_than_quotient_over_divided_value.
rewrite nat_2coercions_identity; reflexivity.
intros.
apply quotient_has_min_multiple_property.
induction H1.
induction H1.
induction H1.
assert (In BBook_N (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x x0)) (proj1 H0) (BBook_succ_in_N x x0))).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H H3 H1); intros.
unfold BB_mult_bin in H4; rewrite valid_BB_mult_nat in H4.
rewrite BBook_succ_nat_S in H4.
rewrite nat_2coercions_identity in H4.
rewrite H2; assumption.
intros.
induction H1.
induction H1.
induction H1.
induction H1.
symmetry; apply min_multiple_is_quotient.
assert (In BBook_N (BB_mult_bin m (app BBook_succ x (BBook_succ_applicable x x0)) (proj1 H0) (BBook_succ_in_N x x0))).
unfold BB_mult_bin; apply application_in_codomain.
generalize (valid_BBook_lt_l _ _ H H4 H1); intros.
unfold BB_mult_bin in H5; rewrite valid_BB_mult_nat in H5.
rewrite BBook_succ_nat_S in H5.
rewrite nat_2coercions_identity in H5.
rewrite H3; assumption.
intros.
apply H2.
do 2 red.
exists (BBook_N_of_nat p).
split.
do 2 red.
exists (In_BBook_nat_coercion p).
apply valid_BBook_lt_r.
assumption.
unfold BB_mult_bin; apply application_in_codomain.
unfold BB_mult_bin; rewrite valid_BB_mult_nat.
rewrite BBook_succ_nat_S.
rewrite nat_2coercions_identity.
rewrite nat_2coercions_identity.
assumption.
rewrite nat_2coercions_identity; reflexivity.
split.
constructor; red; intros.
induction H1; assumption.
generalize (defining_set_of_div_not_empty n m H H0).
intros.
intros H2; apply H1.
inversion H2; intuition.
Qed.

Theorem In_BBook1_nat_coercion: forall (m: nat) (H: m > 0),
  In BBook_N1 (BBook_N_of_nat m).
Proof.
intros m H.
split.
apply In_BBook_nat_coercion.
assert (m <> 0).
intros H0.
symmetry in H0.
generalize H0; apply lt_O_neq.
intuition.
intros H1; apply H0.
apply valid_nat_eq_r.
rewrite <- BBook_zero_nat_zero.
inversion H1; reflexivity.
Qed.

Lemma plus_reg_r : forall n m p, n + p = m + p -> n = m.
Proof.
  intros n m p H.
  rewrite plus_comm in H; symmetry in H; rewrite plus_comm in H; symmetry in H.
  apply plus_reg_l with p; assumption.
Qed.

Lemma mult_reg_l : forall n m p, p > 0 -> p * n = p * m -> n = m.
Proof.
  double induction n m.
  reflexivity.
  intros.
  rewrite mult_0_r in H1.
  rewrite mult_comm in H1.
  simpl in H1.
  symmetry in H1; generalize (plus_is_O _ _ H1); intros H2; induction H2.
  absurd (p <= 0); [ apply gt_not_le; assumption | rewrite H2; intuition ].
  intros.
  rewrite mult_0_r in H1.
  rewrite mult_comm in H1.
  simpl in H1.
  generalize (plus_is_O _ _ H1); intros H2; induction H2.
  absurd (p <= 0); [ apply gt_not_le; assumption | rewrite H2; intuition ].
  intros.
  assert (n1 = n0).
  apply H0 with p.
  assumption.
  apply plus_reg_l with p.
  replace (p * S n0) with (p + p * n0) in H2.
  rewrite mult_comm in H2; simpl in H2.
  rewrite mult_comm in H2; assumption.
  symmetry; rewrite mult_comm; simpl.
  rewrite mult_comm; reflexivity.
  rewrite H3; reflexivity.
Qed.

Lemma mult_reg_r : forall n m p, p > 0 -> n * p = m * p -> n = m.
Proof.
  intros n m p H H0.
  rewrite mult_comm in H0; symmetry in H0; rewrite mult_comm in H0; symmetry in H0.
  apply mult_reg_l with p; assumption.
Qed.

Theorem quotient_irrelevant_divisor_positivity: forall (n m1 m2: nat) (H: m1 > 0) (H0: m2 > 0),
  m1 = m2 -> (proj1_sig (quotient m1 H n)) = (proj1_sig (quotient m2 H0 n)).
Proof.
intros n m1 m2 H H0 H1.
assert (exists r : nat, n = (proj1_sig (quotient m1 H n)) * m1 + r /\ m1 > r).
apply  (proj2_sig (quotient m1 H n)).
induction H2; induction H2.
assert (exists r : nat, n = (proj1_sig (quotient m2 H0 n)) * m2 + r /\ m2 > r).
apply  (proj2_sig (quotient m2 H0 n)).
induction H4; induction H4.
assert (proj1_sig (quotient m1 H n) * m1 + x = proj1_sig (quotient m2 H0 n) * m2 + x0).
rewrite <- H2; rewrite <- H4; reflexivity.
assert (x = x0).
apply unique_modulo with n m2 (proj1_sig (quotient m1 H n)) (proj1_sig (quotient m2 H0 n)).
split.
replace (proj1_sig (quotient m1 H n) * m1) with
  (proj1_sig (quotient m1 H n) * m2) in H2.
rewrite <- H2; reflexivity.
intuition.
rewrite <- H1; assumption.
split.
rewrite <- H4; reflexivity.
assumption.
rewrite H7 in H6.
replace (proj1_sig (quotient m1 H n) * m1) with
  (proj1_sig (quotient m1 H n) * m2) in H6.
apply mult_reg_r with m2; [ assumption | ].
apply plus_reg_r with x0; assumption.
rewrite <- H1; reflexivity.
Qed.

Theorem valid_div_nat_BBook_div_bin: forall (n m: nat) (H: m > 0),
  BBook_N_of_nat (proj1_sig (quotient m H n)) =
  BBook_div_bin (BBook_N_of_nat n) (BBook_N_of_nat m) (In_BBook_nat_coercion n) (In_BBook1_nat_coercion m H).
Proof.
intros n m H.
apply valid_BBook_eq_r.
apply In_BBook_nat_coercion.
apply BBook_div_bin_in_N.
rewrite valid_BBook_div_bin_div_nat.
rewrite nat_2coercions_identity.
rewrite nat_2coercions_identity.
apply quotient_irrelevant_divisor_positivity.
rewrite nat_2coercions_identity.
reflexivity.
Qed.

(* TODO: move this up *)
Theorem valid_BBook_minus_nat: forall (m n: Ensemble BIG_type) (H: In BBook_N m) (H0: In BBook_N n) (H1: BBook_le m n),
  (nat_of_BBook_N (app (BBook_minus m) n (BBook_minus_applicable m n H H0 H1)))
= (minus (nat_of_BBook_N n) (nat_of_BBook_N m)).
Proof.
intros m n H H0 H1.
replace (app (BBook_minus m) n (BBook_minus_applicable m n H H0 H1)) with
  (app (app BB_minus m (BB_minus_applicable m H)) n (indirect_BBook_minus_applicable m n H H0 H1)).
rewrite valid_BB_minus_nat.
reflexivity.
symmetry.
apply identifying_app.
replace (app BB_minus m (BB_minus_applicable m H)) with (BBook_minus m).
apply app_trivial_property.
apply identifying_app.
constructor.
constructor.
assumption.
Qed.

Theorem valid_BBook_minus_BBook: forall (m n: nat) (H: m <= n),
  BBook_N_of_nat (minus n m) =
(app (BBook_minus (BBook_N_of_nat m))
   (BBook_N_of_nat n)
   (BBook_minus_applicable (BBook_N_of_nat m) (BBook_N_of_nat n) (In_BBook_nat_coercion m) (In_BBook_nat_coercion n) (valid_nat_le_l m n H)
)).
Proof.
intros m n H.
apply valid_BBook_eq_r.
apply In_BBook_nat_coercion.
apply application_in_codomain.
rewrite valid_BBook_minus_nat.
do 3 (rewrite  nat_2coercions_identity).
reflexivity.
Qed.

(* TODO: move this in the relevant file *)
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

Theorem valid_BBook_mod_bin_mod_nat: forall (n m: Ensemble BIG_type) (H: In BBook_N n) (H0: In BBook_N1 m),
  nat_of_BBook_N (BBook_mod_bin n m H H0) =
  proj1_sig (modulo (nat_of_BBook_N m) (positive_nat_coercion m H0) (nat_of_BBook_N n)).
Proof.
intros n m H H0.
unfold BBook_mod_bin.
rewrite valid_BBook_minus_nat.
unfold BB_mult_bin.
rewrite valid_BB_mult_nat.
symmetry; apply plus_minus.
rewrite mult_comm.
replace (nat_of_BBook_N (BBook_div_bin n m H H0)) with
  (proj1_sig (quotient (nat_of_BBook_N m) (positive_nat_coercion m H0) (nat_of_BBook_N n))).
generalize (sigma_euclid (nat_of_BBook_N n) (nat_of_BBook_N m) (positive_nat_coercion m H0)); intros.
induction H1; assumption.
rewrite valid_BBook_div_bin_div_nat.
reflexivity.
Qed.

Theorem modulo_irrelevant_divisor_positivity: forall (n m1 m2: nat) (H: m1 > 0) (H0: m2 > 0),
  m1 = m2 -> (proj1_sig (modulo m1 H n)) = (proj1_sig (modulo m2 H0 n)).
Proof.
intros n m1 m2 H H0 H1.
generalize (quotient_irrelevant_divisor_positivity n m1 m2 H H0 H1); intros.
generalize (sigma_euclid n m1 H); intros.
generalize (sigma_euclid n m2 H0); intros.
induction H3; induction H4.
apply plus_reg_l with (proj1_sig (quotient m2 H0 n) * m2).
rewrite <- H4.
rewrite <- H2.
rewrite <- H1.
symmetry; assumption.
Qed.

Theorem valid_mod_nat_BBook_mod_bin: forall (n m: nat) (H: m > 0),
  BBook_N_of_nat (proj1_sig (modulo m H n)) =
  BBook_mod_bin (BBook_N_of_nat n) (BBook_N_of_nat m) (In_BBook_nat_coercion n) (In_BBook1_nat_coercion m H).
Proof.
intros n m H.
apply valid_BBook_eq_r.
apply In_BBook_nat_coercion.
unfold BBook_mod_bin; apply application_in_codomain.
rewrite nat_2coercions_identity.
rewrite valid_BBook_mod_bin_mod_nat.
rewrite nat_2coercions_identity.
apply modulo_irrelevant_divisor_positivity.
rewrite nat_2coercions_identity.
reflexivity.
Qed.

(* Logarithms *)

(* log m (n) :
  min ({ x | x : N & n < exp m (succ x)})    m > 1
with l = log m (n):
l = 0 => n < m
l > 0 => exp m l <= n < exp m (l+1)
*)

(* LOG m (n):
  min ({x | x : N & n <= exp m x}) m > 1
with L = LOG m (n)
L = 0 => n <= 1
L > 0 => exp m (L-1) < n <= exp m L
*)

(* Relations :
 L = l = 0 when n = 0
 L = l when exp m l = n
 L = l + 1 when exp m l < n
*)

