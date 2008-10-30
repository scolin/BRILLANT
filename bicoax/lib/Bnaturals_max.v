
Require Export Bnaturals_ensembles.

(*
*********
maximum
*********
*)

Definition BBook_max (s: Ensemble (Ensemble BIG_type)) := GenUnion s.

Definition Bmax (s: Ensemble nat) := iota _ inhabited_nat (fun x => In s x /\ (forall y, In s y -> y <= x)).

(* The theorems of the BBook related to BBook_min *)

Theorem BBook_max_is_maximal: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite1 BBook_N) s ->
  forall (n: Ensemble BIG_type), In s n -> BBook_le n (BBook_max s).
Proof.
intros.
unfold BBook_le; unfold BBook_max.
apply GenUnion_upper_bound.
assumption.
Qed.

Theorem In_BBook_N_BBook_max: forall (s: Ensemble (Ensemble BIG_type)),
  In (Power_finite1 BBook_N) s -> In BBook_N (BBook_max s).
Proof.
intros.
inversion H.
generalize H1.
pattern s.
apply finite_sets_induction_principle with (Ensemble BIG_type) BBook_N.
assert (In (Singleton (Empty_set (Ensemble BIG_type))) (Empty_set (Ensemble BIG_type))).
intuition.
contradiction.
intros.
unfold BBook_max.
rewrite GenUnion_Union.
rewrite GenUnion_Singleton.
assert ((GenUnion x)=BBook_zero \/ (GenUnion x) <> BBook_zero); [ apply classic | ].
induction H5.
rewrite H5; unfold BBook_zero; rewrite empty_set_1; rewrite neutral_element_1; assumption.
unfold BBook_zero in H5; rewrite empty_set_1 in H5.
assert (x <> (Empty_set _)).
intros H6; apply H5.
rewrite H6.
apply Extensionality_Ensembles; split; red; intros.
do 3 (induction H7); contradiction.
contradiction.
induction H2.
assert (In BBook_N (BBook_max x)).
apply H7.
intros H8; apply H6; induction H8; intuition.
assert (In (times BBook_N BBook_N) (u, BBook_max x)); [ split; assumption | ].
generalize (BBook_N_inequality_trichotomy u (BBook_max x) H9); intros.
induction H10.
induction H10.
rewrite absorption_4; assumption.
induction H10.
unfold BBook_max in H10.
rewrite H10.
rewrite Union_idempotent; assumption.
induction H10.
rewrite Union_commutative.
rewrite absorption_4; assumption.
assumption.
Qed.

Theorem BBook_max_in_its_argument: forall (s: Ensemble (Ensemble BIG_type)),
  In (Power_finite1 BBook_N) s -> In s (BBook_max s).
Proof.
intros s H.
assert (In BBook_N (BBook_max s)).
apply In_BBook_N_BBook_max; assumption.
induction H.
generalize H1.
pattern s.
apply finite_sets_induction_principle with (Ensemble BIG_type) BBook_N.

assert (In (Singleton (Empty_set (Ensemble BIG_type))) (Empty_set (Ensemble BIG_type))).
intuition.
contradiction.

intros.
assert ((BBook_max x)=BBook_zero \/ (BBook_max x) <> BBook_zero); [ apply classic | ].
induction H5.
unfold BBook_max.
rewrite GenUnion_Union.
rewrite GenUnion_Singleton.
unfold BBook_max in H5.
rewrite H5; unfold BBook_zero; rewrite empty_set_1; rewrite neutral_element_1.
left; intuition.
assert (~(In (Singleton (Empty_set _)) x)).
intros H6; apply H5.
induction H6.
unfold BBook_zero; rewrite empty_set_1.
apply Extensionality_Ensembles; split; red; intros.
do 3 (induction H6); contradiction.
contradiction.
induction H2.
generalize (H7 H6); intros.
unfold BBook_max.
rewrite GenUnion_Union.
rewrite GenUnion_Singleton.
assert (In BBook_N (BBook_max x)).
apply In_BBook_N_BBook_max.
constructor; assumption.
assert (In (times BBook_N BBook_N) (u, BBook_max x)); [ split; assumption | ].
generalize (BBook_N_inequality_trichotomy u (BBook_max x) H10); intros.
induction H11.
induction H11.
rewrite (absorption_4 _ u (GenUnion x)).
left; intuition.
unfold BBook_max in H12; assumption.
induction H11.
unfold BBook_max in H11.
rewrite H11.
rewrite Union_idempotent; left; intuition.
induction H11.
rewrite (Union_commutative _ u (GenUnion x)).
rewrite (absorption_4 _ (GenUnion x) u).
unfold BBook_max in H8 , H12.
right; assumption.
assumption.
assumption.
Qed.

(* Validity of min *)

(*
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
*)

(* Properties of minimum *)

(* SC: we use the translation to BBook_N to do the proofs, but thanks to the translation
from nat to BBook_N, doing the proof in N would be as much valid. Bmin being a iota
though, I preferred the BBook_min version. Thus TODO: try proofs purely in nat *)

(*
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


Theorem Bmin_union: forall (a b: Ensemble nat), In (Power_finite1 (Full_set nat)) a -> In (Power_finite1 (Full_set nat)) b ->
Bmin (Union a b) = (Bmin {= (Bmin a), (Bmin b) =}).
Proof.
intros a b H H0.
rewrite (valid_nat_min (Union a b)).
rewrite (valid_nat_min {= (Bmin a), (Bmin b) =}).
assert (
(BBook_min (Ensemble_BBook_N_of_nat (Union a b))) =
(BBook_min (Ensemble_BBook_N_of_nat {=Bmin a, Bmin b=}))
).
rewrite valid_Ensemble_BBook_N_of_nat_Union.
replace (Ensemble_BBook_N_of_nat {=Bmin a, Bmin b=})
  with ({= BBook_min (Ensemble_BBook_N_of_nat a), BBook_min (Ensemble_BBook_N_of_nat b) =}).
unfold BBook_min.
apply GenIntersection_Union2 with BIG.
constructor.
constructor; red; intros; constructor; red; intros; constructor.
assert (~((Ensemble_BBook_N_of_nat a) = (Empty_set _))).
rewrite <- Ensemble_BBook_N_of_nat_empty_coercion.
induction H.
intros H2; apply H1.
assert (a = (Empty_set nat)).
apply Ensemble_BBook_N_of_nat_injective; assumption.
intuition.
intros H2; apply H1; induction H2; intuition.
constructor.
constructor; red; intros; constructor; red; intros; constructor.
assert (~((Ensemble_BBook_N_of_nat b) = (Empty_set _))).
rewrite <- Ensemble_BBook_N_of_nat_empty_coercion.
induction H0.
intros H2; apply H1.
assert (b = (Empty_set nat)).
apply Ensemble_BBook_N_of_nat_injective; assumption.
intuition.
intros H2; apply H1; induction H2; intuition.
rewrite valid_Ensemble_BBook_N_of_nat_Union.
rewrite <- valid_Ensemble_BBook_N_of_nat_singleton.
rewrite <- valid_Ensemble_BBook_N_of_nat_singleton.
rewrite valid_BBook_min.
rewrite valid_BBook_min.
rewrite <-  valid_Ensemble_BBook_N_of_nat.
rewrite <-  valid_Ensemble_BBook_N_of_nat.
reflexivity.
apply Power_finite1_Ensemble_BBook_N_of_nat; assumption.
apply Power_finite1_Ensemble_BBook_N_of_nat; assumption.
rewrite H1; reflexivity.
apply Power_finite1_union_nat.
apply Power_finite1_singleton_nat.
apply Power_finite1_singleton_nat.
apply Power_finite1_union_nat; assumption.
Qed.

Theorem Bmin_union_singleton: forall (a: Ensemble nat) (x: nat), In (Power_finite1 (Full_set nat)) a ->
Bmin (Union a (Singleton x)) = (Bmin {= (Bmin a), x =}).
Proof.
intros a x H.
replace ({=Bmin a, x=}) with ({=Bmin a, (Bmin (Singleton x))=}).
apply Bmin_union.
assumption.
constructor.
constructor.
apply Singleton_is_finite.
red; intros; constructor.
intros H0.
assert ((Singleton x) <> (Empty_set nat)).
apply Inhabited_not_empty.
apply Inhabited_intro with (x := x); intuition.
induction H0.
apply H1; reflexivity.
replace (Bmin (Singleton x)) with x.
reflexivity.
symmetry; apply Bmin_singleton.
Qed.
*)