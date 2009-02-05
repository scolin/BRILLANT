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

Require Export Bfinite_subsets.
Require Export Bgeneralized_union_inter.
Require Export Bnaturals_basics.
Require Export Bnaturals_min.
Require Export Bnaturals_iterate.

(**
  * Cardinal
  *)

(**
  The cardinal is defined as per Bcardinal in Bnaturals_basics. Reminder:

  [Definition Bcardinal (S: Type) (s: Ensemble S) :=
    iota _ inhabited_nat (fun n => cardinal S s n).]
*)

Theorem iterated_genfin_applicable: forall (S: Type) (s: Ensemble S) (t: Ensemble (Ensemble S)) (n: nat),
  In (domain (genfin s)) t ->
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (iter (Power_set (Power_set s)) (genfin s) n)
/\ In (domain (iter (Power_set (Power_set s)) (genfin s) n)) t.
Proof.
intros S s t n H.
generalize (Bfinite_is_total S s); intros.
generalize (iterate_total_function _ _ (genfin s)  H0 n); intros.
inversion H1.
rewrite H3.
split.
assumption.
inversion H.
induction H5.
inversion H5.
assumption.
Qed.

Theorem empty_set_singleton_in_genfin_domain: forall (S: Type) (s: Ensemble S),
  In (domain (genfin s)) (Singleton (Empty_set S)).
Proof.
intros S s.
constructor.
exists (Union (Singleton (Empty_set S)) (image (add s) (times s (Singleton (Empty_set S))))).
constructor.
constructor; red; intros.
inversion H.
constructor; red; intros; contradiction.
reflexivity.
Qed.

(** Another version of previous_theorems *)

Theorem Easy_laws_funct_02: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U)
  (p: Ensemble (S*T)) (q: Ensemble (T*U)) (x: S),
  In (partial_function s t) p -> In (partial_function t u) q -> In (domain (composition p q)) x ->
  forall (applicable_pq : (In (partial_function s u) (composition p q) /\ In (domain (composition p q)) x))
  (applicable_p:(In (partial_function s t) p /\ In (domain p) x))
  (applicable_q:(In (partial_function t u) q /\ In (domain q) (app p x applicable_p))),
  app (composition p q) x applicable_pq = app q (app p x applicable_p) applicable_q.
Proof.
intros S T U s t u p q x H H0 H1 Hpq Hp Hq.
symmetry; apply identifying_app.
constructor; exists (app p x Hp).
split.
apply app_trivial_property.
apply app_trivial_property.
Qed.

Theorem Easy_laws_funct_03: forall (S: Type) (s: Ensemble S) (x: S)
  (_: In s x) (applicable_id:(In (partial_function s s) (id s) /\ In (domain (id s)) x)),
  app (id(s)) x applicable_id = x.
Proof.
intros S s x H H0.
symmetry; apply identifying_app.
constructor; [ constructor; assumption | reflexivity ].
Qed.

Theorem genfin_application_adds_elements: forall (S: Type) (r: Ensemble (Ensemble S)) (s y: Ensemble S) (x: S),
  Included r (Power_set s) -> In r y -> Included (Add S y x) s ->
  exists H:(In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s) /\ In (domain (genfin s)) r),
  In (app (genfin s) r H) (Add S y x).
Proof.
intros S r s y x H H0 H1.
generalize (Bfinite_is_total S s); intros.
inversion H2.
assert (In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s) /\ In (domain (genfin s)) r).
rewrite H4.
split; [ intuition | constructor; assumption ].
exists H6.
unfold genfin.
apply abstract_lambda.
right.
red; apply image_intro with (x,y).
split.
constructor.
apply H1.
right; intuition.
assumption.
constructor.
constructor.
apply H1; right; intuition.
apply H; assumption.
apply Extensionality_Ensembles; split; red; intros.
induction H7.
right; assumption.
left; assumption.
induction H7.
right; assumption.
left; assumption.
Qed.

Theorem genfin_application_adds_elements_noex: forall (S: Type) (r: Ensemble (Ensemble S)) (s y: Ensemble S) (x: S)
  (H: (In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s) /\ In (domain (genfin s)) r)),
  Included r (Power_set s) -> In r y -> Included (Add S y x) s ->
  In (app (genfin s) r H) (Add S y x).
Proof.
intros S r s y x H H0 H1 H2.
generalize (genfin_application_adds_elements S r s y x H0 H1 H2); intros.
induction H3.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ r H x0).
assumption.
Qed.

Theorem finite_subsets_QuantifiedUnion_left: forall (S: Type) (s: Ensemble S),
  Included (Power_finite s)
  (QuantifiedUnion (Full_set nat)
  (fun n =>
    app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s)))).
Proof.
intros S s.
red; intros.
induction H.
induction H.
constructor.
exists 0.
split.
constructor.
assert (In (Power_set (Power_set s)) (Singleton (Empty_set S))).
constructor; red; intros.
inversion H.
constructor; red; intros; contradiction.
simpl.
rewrite Easy_laws_funct_03; [ intuition | assumption ].
assert (Included A s); [ intuition | ].
generalize (IHFinite H2); intros.
constructor.
do 3 (induction H3).
exists (Datatypes.S x0).
split; [ constructor | ].
generalize (Bfinite_is_total S s); intros.
assert (In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s) /\ In (domain (genfin s)) (Singleton (Empty_set S))).
inversion H5.
rewrite H7.
split; [ assumption | ].
constructor; red; intros.
inversion H9.
constructor; red; intros; contradiction.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s)))
    (iter (Power_set (Power_set s)) (genfin s) x0)
/\ In (domain (iter (Power_set (Power_set s)) (genfin s) x0)) (Singleton (Empty_set S))).
split.
apply iterate_partial_function; intuition.
generalize (iterate_total_function _ (Power_set (Power_set s)) (genfin s) H5 x0); intros.
inversion H7.
rewrite H9.
constructor; red; intros.
inversion H11.
constructor; red; intros; contradiction.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s)
/\ In (domain (genfin s)) (app (iter (Power_set (Power_set s)) (genfin s) x0) (Singleton (Empty_set S)) H7)).
split.
exact (proj1 H6).
inversion H5; rewrite H9.
apply application_in_codomain.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s)))
    (composition (iter (Power_set (Power_set s)) (genfin s) x0) (genfin s))
/\ In (domain (composition (iter (Power_set (Power_set s)) (genfin s) x0) (genfin s))) (Singleton (Empty_set S))).
split.
apply Membership_laws_08 with (Power_set (Power_set s)).
split.
apply iterate_partial_function.
exact (proj1 H6).
exact (proj1 H6).
assert (domain (composition (iter (Power_set (Power_set s)) (genfin s) x0) (genfin s)) = domain (iter (Power_set (Power_set s)) (genfin s) x0)).
apply Equality_laws_dom_04 with (Power_set (Power_set s)) (Power_set (Power_set s)) (Power_set (Power_set s)).
split.
split.
inversion H7.
inversion H9; assumption.
inversion H6.
inversion H9; assumption.
inversion H5.
rewrite H10.
red; intros.
inversion H12.
induction H13.
inversion H7.
inversion H15.
inversion H17.
inversion H20.
generalize (H22 (x2, x1) H13); intros.
inversion H24.
assumption.
rewrite H9.
exact (proj2 H7).
replace
  (app (iter (Power_set (Power_set s)) (genfin s) (Datatypes.S x0)) (Singleton (Empty_set S))
     (iterated_genfin_applicable S s (Singleton (Empty_set S)) (Datatypes.S x0) (empty_set_singleton_in_genfin_domain S s)))
  with
  (app (composition (iter (Power_set (Power_set s)) (genfin s) x0) (genfin s)) (Singleton (Empty_set S)) H9)
.
rewrite Easy_laws_funct_02 with
  (Ensemble (Ensemble S)) (Ensemble (Ensemble S)) (Ensemble (Ensemble S))
  (Power_set (Power_set s)) (Power_set (Power_set s)) (Power_set (Power_set s))
  (iter (Power_set (Power_set s)) (genfin s) x0)
  (genfin s)
  (Singleton (Empty_set S))
  H9
  H7
  H8.
(* TODO: maybe H7 is actually not needed, iterated_genfin_applicable... should suffice *)
apply genfin_application_adds_elements_noex.
assert (In (Power_set (Power_set s)) (app (iter (Power_set (Power_set s)) (genfin s) x0) (Singleton (Empty_set S)) H7)).
apply application_in_codomain.
induction H10; assumption.
rewrite (irrelevant_applicability  _ _ _ _ _ _ _ (Singleton (Empty_set S)) H7 (iterated_genfin_applicable S s (Singleton (Empty_set S)) x0 (empty_set_singleton_in_genfin_domain S s))).
assumption.
assumption.
exact (proj1 H7).
exact (proj1 H6).
exact (proj2 H9).
apply identifying_app.
rewrite iterate_successor.
apply app_trivial_property.
inversion H6.
inversion H10; assumption.
Qed.

Theorem any_iteration_of_genfin_is_finite: forall (S: Type) (s: Ensemble S) (n: nat),
  forall (y: Ensemble S),
  In (app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S))
         (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s))
      ) y ->
  In (Power_finite s) y.
Proof.
intros S s n.
induction n.
simpl.
intros.
assert (Included (Singleton (Empty_set S)) (Power_finite s)).
red; intros.
inversion H0.
constructor.
left.
intuition.
apply H0.
replace (app (id (Power_set (Power_set s))) (Singleton (Empty_set S))
                  (iterated_genfin_applicable S s (Singleton (Empty_set S)) 0 (empty_set_singleton_in_genfin_domain S s))
              )
with
  (Singleton (Empty_set S)) in H.
assumption.
apply identifying_app.
constructor.
constructor; constructor; red; intros; inversion H1; constructor; intuition.
reflexivity.
intros.
generalize (Bfinite_is_total S s); intros.
inversion H0.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s)))
    (iter (Power_set (Power_set s)) (genfin s) n)
/\ In (domain (iter (Power_set (Power_set s)) (genfin s) n)) (Singleton (Empty_set S))).
split.
apply iterate_partial_function; intuition.
generalize (iterate_total_function _ (Power_set (Power_set s)) (genfin s) H0 n); intros.
inversion H4.
rewrite H6.
constructor; red; intros.
inversion H8.
constructor; red; intros; contradiction.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s)))
    (composition (iter (Power_set (Power_set s)) (genfin s) n) (genfin s))
/\ In (domain (composition (iter (Power_set (Power_set s)) (genfin s) n) (genfin s))) (Singleton (Empty_set S))).
split.
apply Membership_laws_08 with (Power_set (Power_set s)).
split.
apply iterate_partial_function; assumption.
assumption.
assert (domain (composition (iter (Power_set (Power_set s)) (genfin s) n) (genfin s)) = domain (iter (Power_set (Power_set s)) (genfin s) n)).
apply Equality_laws_dom_04 with (Power_set (Power_set s)) (Power_set (Power_set s)) (Power_set (Power_set s)).
split.
split.
inversion H4.
inversion H5; assumption.
inversion H1; assumption.
rewrite H2.
red; intros.
inversion H5.
induction H6.
inversion H4.
inversion H8.
inversion H10.
inversion H13.
generalize (H15 (x0, x) H6); intros.
inversion H17.
assumption.
rewrite H5.
intuition.
replace
  (app (iter (Power_set (Power_set s)) (genfin s) (Datatypes.S n)) (Singleton (Empty_set S))
     (iterated_genfin_applicable S s (Singleton (Empty_set S)) (Datatypes.S n) (empty_set_singleton_in_genfin_domain S s)))
  with
  (app (composition (iter (Power_set (Power_set s)) (genfin s) n) (genfin s)) (Singleton (Empty_set S)) H5)
in H.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s)
/\ In (domain (genfin s)) (app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) H4)).
split; [ exact H1 | ].
rewrite H2; apply application_in_codomain.
rewrite (Easy_laws_funct_02
  (Ensemble (Ensemble S)) (Ensemble (Ensemble S)) (Ensemble (Ensemble S))
  (Power_set (Power_set s)) (Power_set (Power_set s)) (Power_set (Power_set s))
  (iter (Power_set (Power_set s)) (genfin s) n)
  (genfin s)
  (Singleton (Empty_set S))
  (proj1 H4)
  H1
  (proj2 H5)
  H5
  H4
  H6)
in H.
(* TODO: the inverse of abstract_lambda *)
replace (app (genfin s) (app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) H4) H6)
with
   (Union (Singleton (Empty_set S)) (image (add s) (times s (app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) H4))))
in H.
inversion H.
inversion H7.
constructor.
left.
intuition.
inversion H7.
induction H9.
inversion H11.
inversion H9.
rewrite H15.
rewrite <- H18; simpl.
apply augmented_set_in_finite_sets.
constructor; [ assumption | ].
apply IHn.
rewrite (irrelevant_applicability  _ _ _ _ _ _ _ (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s)) H4).
assumption.
unfold genfin.
apply abstract_lambda.
reflexivity.
apply identifying_app.
rewrite iterate_successor.
apply app_trivial_property.
inversion H1; assumption.
Qed.


Theorem finite_subsets_QuantifiedUnion_right: forall (S: Type) (s: Ensemble S),
  Included
  (QuantifiedUnion (Full_set nat)
   (fun n =>
     app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s))))
  (Power_finite s).
Proof.
intros S s.
red; intros.
do 3 (induction H).
apply any_iteration_of_genfin_is_finite with x.
assumption.
Qed.

(**
  property 3.5.14, BBook: section 3.5.9, p.167
  *)
Theorem finite_subsets_QuantifiedUnion: forall (S: Type) (s: Ensemble S),
  Power_finite s =
  QuantifiedUnion (Full_set nat)
  (fun n =>
    app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s))).
Proof.
intros S s.
(* not specifying the arguments does not work, go figure... *)
apply (Extensionality_Ensembles _ (Power_finite s) (QuantifiedUnion (Full_set nat)
  (fun n =>
    app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s))))).
split; red; intros.
apply finite_subsets_QuantifiedUnion_left; assumption.
apply finite_subsets_QuantifiedUnion_right; assumption.
Qed.

(**
  consequence of property 3.5.14, BBook: section 3.5.9, p.168
  *)
Theorem genfin_iterations_not_empty_for_given_finite_set: forall (S: Type) (s t: Ensemble S),
  In (Power_finite s) t
  <->
  (Comprehension (fun n => In (app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s))) t))
  <> (Empty_set nat).
Proof.
intros S s.
split.
intros.
rewrite finite_subsets_QuantifiedUnion in H.
do 3 (induction H).
apply (Inhabited_not_empty nat).
apply Inhabited_intro with x.
assumption.
intros.
rewrite finite_subsets_QuantifiedUnion.
constructor.
generalize (not_empty_Inhabited nat _ H); intros.
induction H0.
exists x.
split.
constructor.
assumption.
Qed.

(**
  ** Cardinal: validity
  *)

Theorem Bcardinal_cardinal: forall (S: Type) (s t: Ensemble S),
  In (Power_finite s) t -> cardinal S t (Bcardinal S t).
Proof.
intros S s t H.
induction H.
induction H.
replace (Bcardinal S (Empty_set S)) with O.
left.
unfold Bcardinal; apply iota_ind.
intros.
induction H.
symmetry; apply H1.
left.
exists O.
split.
left.
intros.
apply cardinal_Empty with S; assumption.
replace (Bcardinal S (Add S A x)) with (Datatypes.S (Bcardinal S A)).
right.
apply IHFinite.
red; intros; apply H0.
left; assumption.
assumption.
unfold Bcardinal at 2; apply iota_ind.
intros.
induction H2.
symmetry; apply H3.
right.
apply IHFinite.
red; intros; apply H0.
left; assumption.
assumption.
exists (Datatypes.S (Bcardinal S A)).
split.
right.
apply IHFinite.
red; intros; apply H0.
left; assumption.
assumption.
intros.
apply cardinal_unicity with S (Add S A x).
right.
apply IHFinite.
red; intros; apply H0.
left; assumption.
assumption.
assumption.
Qed.

Theorem Bcardinal_implies_cardinal: forall (S: Type) (s t: Ensemble S) (n: nat),
  In (Power_finite s) t -> Bcardinal S t = n -> cardinal S t n.
Proof.
intros S s t n H H0.
rewrite <- H0; apply Bcardinal_cardinal with s.
assumption.
Qed.

Theorem cardinal_implies_Bcardinal: forall (S: Type) (s t: Ensemble S) (n: nat),
  In (Power_finite s) t -> cardinal S t n -> Bcardinal S t = n.
Proof.
intros S s t n H H0.
apply cardinal_unicity with S t.
apply Bcardinal_cardinal with s; assumption.
assumption.
Qed.

(**
  Note/TODO: the following theorems about Bmin should rather appear in
  Bnaturals_min.
  *)

Theorem minimum_property_implies_is_minimum: forall (s: Ensemble nat) (x: nat),
  In s x -> (forall (n: nat), In s n -> x <= n) -> x = Bmin s.
Proof.
intros s x H H0.
unfold Bmin; apply iota_ind.
intros.
induction H1.
symmetry; apply H2; intuition.
exists x.
split.
intuition.
intros.
induction H1.
apply le_antisym.
apply H0; assumption.
apply H2; assumption.
Qed.


(**
  Note: this theorem depends on the dec_inh_nat_subset_has_unique_least_element
  lemma put in Arith/Wf_nat as of coq 8.2 rc2. Use with coq 8.1 will probably
  require the inclusion of the Logic/ChoiceFacts module, where this lemma
  was defined initially.
  *)
Theorem minimum_implies_minimum_property: forall (s: Ensemble nat) (x: nat),
  In s x -> x = Bmin s -> (forall (n: nat), In s n -> x <= n).
Proof.
intros s x H H0.
assert (forall (z: nat), In s z \/ ~(In s z)); [ intros z; apply classic | ].
assert (exists x, In s x); [ exists x; assumption | ].
generalize (dec_inh_nat_subset_has_unique_least_element s H1 H2); intros.
assert (In s (Bmin s) /\ (forall (y: nat), In s y -> Bmin s <= y)).
pattern (Bmin s).
unfold Bmin; apply iota_ind.
intros.
induction H5.
assumption.
unfold has_unique_least_element in H3.
exact H3.
induction H5.
rewrite H0; apply H6.
assumption.
Qed.


(**
  BBook: section 3.5.9, p.168, array 1

Theorem valid_cardinal: forall (S: Type) (s t: Ensemble S), In (Power_finite s) t ->
  Bcardinal S t = Bmin (Comprehension (fun n => In (app (iter (Power_set (Power_set s)) (genfin s) n) (Singleton (Empty_set S)) (iterated_genfin_applicable S s (Singleton (Empty_set S)) n (empty_set_singleton_in_genfin_domain S s))) t)).
Proof.
intros S s t H.
rewrite finite_subsets_QuantifiedUnion in H.
do 3 (induction H).
induction x.
simpl in H0.
assert ((app (id (Power_set (Power_set s))) (Singleton (Empty_set S))
                  (iterated_genfin_applicable S s (Singleton (Empty_set S)) 0 (empty_set_singleton_in_genfin_domain S s))
              )
  = (Singleton (Empty_set S))).
symmetry; apply identifying_app.
constructor.
constructor; constructor; red; intros; inversion H1; constructor; intuition.
reflexivity.
rewrite H1 in H0.
inversion H0.
replace (Bcardinal S (Empty_set S)) with O.
apply minimum_property_implies_is_minimum.
do 2 red.
simpl; rewrite H1; intuition.
intros; intuition.
apply cardinal_Empty with S.
apply Bcardinal_cardinal with s.
constructor.
left.
red; intros; contradiction.
generalize (Bfinite_is_total S s); intros.
inversion H1.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s)))
    (iter (Power_set (Power_set s)) (genfin s) x)
/\ In (domain (iter (Power_set (Power_set s)) (genfin s) x)) (Singleton (Empty_set S))).
split.
apply iterate_partial_function; intuition.
generalize (iterate_total_function _ (Power_set (Power_set s)) (genfin s) H1 x); intros.
inversion H5.
rewrite H7.
constructor; red; intros.
inversion H9.
constructor; red; intros; contradiction.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s)))
    (composition (iter (Power_set (Power_set s)) (genfin s) x) (genfin s))
/\ In (domain (composition (iter (Power_set (Power_set s)) (genfin s) x) (genfin s))) (Singleton (Empty_set S))).
split.
apply Membership_laws_08 with (Power_set (Power_set s)).
split.
apply iterate_partial_function; assumption.
assumption.
assert (domain (composition (iter (Power_set (Power_set s)) (genfin s) x) (genfin s)) = domain (iter (Power_set (Power_set s)) (genfin s) x)).
apply Equality_laws_dom_04 with (Power_set (Power_set s)) (Power_set (Power_set s)) (Power_set (Power_set s)).
split.
split.
inversion H5.
inversion H6; assumption.
inversion H2; assumption.
rewrite H3.
red; intros.
inversion H6.
induction H7.
inversion H5.
inversion H9.
inversion H11.
inversion H14.
generalize (H16 (x1, x0) H7); intros.
inversion H18.
assumption.
rewrite H6.
intuition.
replace
  (app (iter (Power_set (Power_set s)) (genfin s) (Datatypes.S x)) (Singleton (Empty_set S))
     (iterated_genfin_applicable S s (Singleton (Empty_set S)) (Datatypes.S x) (empty_set_singleton_in_genfin_domain S s)))
  with
  (app (composition (iter (Power_set (Power_set s)) (genfin s) x) (genfin s)) (Singleton (Empty_set S)) H6)
in H0.
assert (
  In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s)
/\ In (domain (genfin s)) (app (iter (Power_set (Power_set s)) (genfin s) x) (Singleton (Empty_set S)) H5)).
split; [ exact H2 | ].
rewrite H3; apply application_in_codomain.
rewrite (Easy_laws_funct_02
  (Ensemble (Ensemble S)) (Ensemble (Ensemble S)) (Ensemble (Ensemble S))
  (Power_set (Power_set s)) (Power_set (Power_set s)) (Power_set (Power_set s))
  (iter (Power_set (Power_set s)) (genfin s) x)
  (genfin s)
  (Singleton (Empty_set S))
  (proj1 H5)
  H2
  (proj2 H6)
  H6
  H5
  H7)
in H0.
*)
(* TODO: the inverse of abstract_lambda *)
(**
replace (app (genfin s) (app (iter (Power_set (Power_set s)) (genfin s) x) (Singleton (Empty_set S)) H5) H7)
with
   (Union (Singleton (Empty_set S)) (image (add s) (times s (app (iter (Power_set (Power_set s)) (genfin s) x) (Singleton (Empty_set S)) H5))))
in H0.
inversion H0.
inversion H8.
replace (Bcardinal S (Empty_set S)) with O.
apply minimum_property_implies_is_minimum.
do 2 red.
assert ((app (id (Power_set (Power_set s))) (Singleton (Empty_set S))
                  (iterated_genfin_applicable S s (Singleton (Empty_set S)) 0 (empty_set_singleton_in_genfin_domain S s))
              )
  = (Singleton (Empty_set S))).
symmetry; apply identifying_app.
constructor.
constructor; constructor; red; intros; inversion H11; constructor; intuition.
reflexivity.
simpl; rewrite H11; intuition.
intros; intuition.
apply cardinal_Empty with S.
apply Bcardinal_cardinal with s.
constructor.
left.
red; intros; contradiction.
inversion H8.
induction x1.


Qed.
*)
