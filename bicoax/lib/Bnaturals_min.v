
Require Export Bnaturals_ensembles.

(* 
*********
minimum
*********
*)

Definition BBook_min (s: Ensemble (Ensemble BIG_type)) := GenIntersection s.

Definition Bmin (s: Ensemble nat) := iota _ inhabited_nat (fun x => In s x /\ (forall y, In s y -> x <= y)).

(* The theorems of the BBook related to BBook_min *)

Theorem BBook_min_is_minimal: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite1 BBook_N) s ->
  forall (n: Ensemble BIG_type), In s n -> BBook_le (BBook_min s) n.
Proof.
intros.
unfold BBook_le; unfold BBook_min.
apply GenIntersection_lower_bound.
assumption.
Qed.

Theorem paradoxical_BBook_min: forall (s: Ensemble (Ensemble BIG_type)),
  In (Power_finite1 BBook_N) s ->
  NotIn s (BBook_min s) ->
  forall (n: Ensemble BIG_type), In BBook_N n -> forall (m: Ensemble BIG_type), In s m -> BBook_le n m.
Proof.
intros s H H0 n H1.
pattern n; apply BBook_principle_of_mathematical_induction.

intros.
unfold BBook_le; unfold BBook_zero; rewrite empty_set_1; red; intros; contradiction.

intros n0 H2 H3 m H4.
apply  preliminary_to_trichotomy2.
induction H.
induction H.
apply H6; assumption.
assert (In s n0 \/ ~(In s n0)); [ apply classic | ].
induction H5.
assert (BBook_le n0 (BBook_min s)).
unfold BBook_le; unfold BBook_min; apply GenIntersection_greatest_lower_bound with m.
apply H3; assumption.
intros; apply H3; assumption.
assert (BBook_le (BBook_min s) n0).
apply BBook_min_is_minimal; assumption.
assert (n0 = (BBook_min s)).
apply Extensionality_Ensembles; split; assumption.
rewrite H8 in H5.
contradiction.
generalize (H3 m H4); intros.
split.
intros H7; rewrite H7 in H5; contradiction.
exact H6.

assumption.
Qed.

Theorem BBook_min_in_its_argument: forall (s: Ensemble (Ensemble BIG_type)),
  In (Power_finite1 BBook_N) s -> In s (BBook_min s).
Proof.
intros s H.
assert (exists k, In BBook_N k /\ In s k).
assert (Inhabited (Ensemble BIG_type) s).
apply not_empty_Inhabited.
induction H.
intros H1; apply H0; rewrite H1; intuition.
induction H0.
exists x.
split.
induction H.
induction H.
apply H2; assumption.
assumption.
induction H0.
apply NNPP; intros H1.
generalize (paradoxical_BBook_min s H H1); intros.
generalize (BBook_succ_in_N x (proj1 H0)); intros.
generalize (H2 _ H3); intros.
generalize (H4 x (proj2 H0)); intros.
rewrite (BBook_succ_nat_S x (proj1 H0)) in H5.
assert (BBook_le (BBook_N_of_nat (S (nat_of_BBook_N x))) (BBook_N_of_nat (nat_of_BBook_N x))).
rewrite BBook_N_2coercions_identity; [ assumption | ].
inversion H0; assumption.
generalize (proj2 (valid_nat_le _ _) H6).
apply le_Sn_n.
Qed.

(* Validity of min *)

Theorem In_BBook_N_BBook_min: forall (s: Ensemble (Ensemble BIG_type)),
  In (Power_finite1 BBook_N) s -> In BBook_N (BBook_min s).
Proof.
intros.
inversion H.
induction H0.
apply H2.
apply BBook_min_in_its_argument.
assumption.
Qed.

Theorem BBook_min_in_its_argument_coerced: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite1 BBook_N) s ->
  In (Ensemble_nat_of_BBook_N s) (nat_of_BBook_N (BBook_min s)).
Proof.
intros s H.
apply (proj1 (valid_Ensemble_BBook_N_belonging s (BBook_min s) H (In_BBook_N_BBook_min s H))).
apply BBook_min_in_its_argument.
assumption.
Qed.

Theorem BBook_min_is_minimal_coerced: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite1 BBook_N) s ->
  forall (y:nat), In (Ensemble_nat_of_BBook_N s) y -> nat_of_BBook_N (BBook_min s) <= y.
Proof.
intros s H.
intros.
induction H0.
rewrite <- nat_2coercions_identity.
apply (proj1 (valid_BBook_le (BBook_min s) (BBook_N_of_nat y)
(In_BBook_N_BBook_min s H) (In_BBook_nat_coercion y))).
apply BBook_min_is_minimal.
assumption.
rewrite (proj2 H0).
rewrite BBook_N_2coercions_identity; [  intuition | ].
induction H; induction H.
apply H2; intuition.
Qed.

Theorem valid_BBook_min: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite1 BBook_N) s ->
  BBook_min s = BBook_N_of_nat (Bmin (Ensemble_nat_of_BBook_N s)).
Proof.
intros s H.
unfold Bmin; apply iota_ind.

intros.
induction H0.
rewrite (proj2 (valid_BBook_eq  (BBook_min s) (BBook_N_of_nat b)
(In_BBook_N_BBook_min s H) (In_BBook_nat_coercion b) )).
reflexivity.
rewrite nat_2coercions_identity.
symmetry; apply H1.
split.
apply BBook_min_in_its_argument_coerced; assumption.
apply BBook_min_is_minimal_coerced; assumption.

exists (nat_of_BBook_N (BBook_min s)).
split.
split.
apply BBook_min_in_its_argument_coerced; assumption.
apply BBook_min_is_minimal_coerced; assumption.
intros.
induction H0.
induction H0.
induction H0.
apply le_antisym.
rewrite H2.
assert (In BBook_N x).
induction H; induction H.
apply H4; assumption.
apply (proj1 (valid_BBook_le (BBook_min s) x (In_BBook_N_BBook_min s H) H3)).
apply BBook_min_is_minimal; assumption.
apply H1.
apply BBook_min_in_its_argument_coerced; assumption.
Qed.

Theorem valid_nat_min: forall (s: Ensemble nat), In (Power_finite1 (Full_set nat)) s ->
  Bmin s = nat_of_BBook_N (BBook_min (Ensemble_BBook_N_of_nat s)).
Proof.
intros s H.
apply (proj2 (valid_nat_eq
  (Bmin s)
  (nat_of_BBook_N (BBook_min (Ensemble_BBook_N_of_nat s)))
)).
rewrite BBook_N_2coercions_identity.
rewrite valid_BBook_min.
rewrite <- valid_Ensemble_BBook_N_of_nat.
reflexivity.
apply Power_finite1_Ensemble_BBook_N_of_nat; assumption.
apply In_BBook_N_BBook_min.
apply Power_finite1_Ensemble_BBook_N_of_nat; assumption.
Qed.

(* Properties of minimum *)

Theorem Bmin_singleton: forall (a: nat), Bmin (Singleton a) = a.
Proof.
intros.
assert (Bmin (Singleton a) = nat_of_BBook_N (BBook_N_of_nat a)).
rewrite valid_nat_min.
assert (In BBook_N (BBook_min (Ensemble_BBook_N_of_nat (Singleton a)))).
apply In_BBook_N_BBook_min.
apply Power_finite1_Ensemble_BBook_N_of_nat.
apply Power_finite1_singleton_nat.
apply (proj1 (valid_BBook_eq _ _ H (In_BBook_nat_coercion a))).
unfold BBook_min.
replace (Ensemble_BBook_N_of_nat (Singleton a)) with (Singleton (BBook_N_of_nat a)).
apply GenIntersection_Singleton.
apply valid_Ensemble_BBook_N_of_nat_singleton.
apply Power_finite1_singleton_nat.
rewrite H.
rewrite nat_2coercions_identity; reflexivity.
Qed.

Theorem Bmin_doubleton1: forall (a b:nat), a <= b -> Bmin {= a, b =} = a.
Proof.
intros a b H.
assert (Bmin {= a, b =} = nat_of_BBook_N (BBook_N_of_nat a)).
rewrite valid_nat_min.
assert (In BBook_N (BBook_min (Ensemble_BBook_N_of_nat {= a, b =}))).
apply In_BBook_N_BBook_min.
apply Power_finite1_Ensemble_BBook_N_of_nat.
apply Power_finite1_union_nat.
apply Power_finite1_singleton_nat.
apply Power_finite1_singleton_nat.
apply (proj1 (valid_BBook_eq _ _ H0 (In_BBook_nat_coercion a))).
replace (BBook_N_of_nat a) with (Intersection (BBook_N_of_nat a) (BBook_N_of_nat b)).
unfold BBook_min.
replace (Ensemble_BBook_N_of_nat (Union (Singleton a) (Singleton b))) with (Union (Singleton (BBook_N_of_nat a)) (Singleton (BBook_N_of_nat b))).
apply GenIntersection_Doubleton.
rewrite valid_Ensemble_BBook_N_of_nat_Union.
apply Extensionality_Ensembles; split; red; intros.
induction H1; induction H1.
left; apply (proj1 (valid_Ensemble_nat_belonging (Singleton a) a)); intuition.
right; apply (proj1 (valid_Ensemble_nat_belonging (Singleton b) b)); intuition.
induction H1.
left; rewrite valid_Ensemble_BBook_N_of_nat_singleton; assumption.
right; rewrite valid_Ensemble_BBook_N_of_nat_singleton; assumption.
apply Extensionality_Ensembles; split; red; intros.
induction H1; assumption.
assert (BBook_le (BBook_N_of_nat a) (BBook_N_of_nat b)).
apply (proj1 (valid_nat_le a b)); assumption.
split; [ | apply H2 ]; assumption.
apply Power_finite1_union_nat.
apply Power_finite1_singleton_nat.
apply Power_finite1_singleton_nat.
rewrite nat_2coercions_identity in H0.
assumption.
Qed.

Theorem Bmin_doubleton2: forall (a b:nat), b <= a -> Bmin {= a, b =} = b.
Proof.
intros a b H.
assert ( {= a, b =} = {= b, a =} ).
intuition.
rewrite H0.
apply Bmin_doubleton1; assumption.
Qed.

(*
Theorem Bmin_union: forall (a b: Ensemble nat), Bmin (Union a b) = (Bmin {= (Bmin a), (Bmin b) =}).
Proof.
intros a b.
assert (Bmin a <= Bmin b \/ Bmin b <= Bmin a).
generalize (le_or_lt (Bmin a) (Bmin b)).
intuition.
induction H.
rewrite Bmin_doubleton1; [ | assumption ].
assert (BBook_le (BBook_N_of_nat (Bmin a)) (BBook_N_of_nat (Bmin b))).
apply (proj1 (valid_nat_le (Bmin a) (Bmin b))); assumption.
apply (proj2 (valid_nat_eq (Bmin (Union a b)) (Bmin a))).
replace (BBook_N_of_nat (Bmin a)) with (BBook_N_of_nat (Bmin (Ensemble_nat_of_BBook_N (Ensemble_BBook_N_of_nat a)))).
rewrite <- valid_BBook_min.
*)
