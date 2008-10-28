
Require Export Bnaturals_basics.

(* Transform a subset of BBook_N into a subset of Full_set nat and vice-versa *)

Definition Ensemble_BBook_N_of_nat (s: Ensemble nat) :=
fun x => exists y, In s y /\ x = BBook_N_of_nat y.

Definition Ensemble_nat_of_BBook_N (s: Ensemble (Ensemble BIG_type)) :=
fun x => exists y, In s y /\ x = nat_of_BBook_N y.

Theorem valid_Ensemble_BBook_N_of_nat: forall (s: Ensemble nat), 
s = Ensemble_nat_of_BBook_N (Ensemble_BBook_N_of_nat s).
Proof.
intros.
apply Extensionality_Ensembles; split.

red; intros.
red; red.
exists (BBook_N_of_nat x).
split.
red; red.
exists (nat_of_BBook_N (BBook_N_of_nat x)).
split.
rewrite nat_2coercions_identity; assumption.
rewrite BBook_N_2coercions_identity.
reflexivity.
apply In_BBook_nat_coercion.
rewrite nat_2coercions_identity; reflexivity.

red; intros.
induction H.
induction H.
induction H.
induction H.
rewrite H1 in H0.
rewrite nat_2coercions_identity in H0.
rewrite H0; assumption.
Qed.


Theorem valid_Ensemble_nat_of_BBook_N: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite BBook_N) s ->
s = Ensemble_BBook_N_of_nat (Ensemble_nat_of_BBook_N s).
Proof.
intros.
apply Extensionality_Ensembles; split.

red; intros.
red; red.
exists (nat_of_BBook_N x).
split.
red; red.
exists (BBook_N_of_nat (nat_of_BBook_N x)).
split.
rewrite BBook_N_2coercions_identity.
assumption.
induction H.
apply H1; assumption.
rewrite nat_2coercions_identity.
reflexivity.
rewrite BBook_N_2coercions_identity.
reflexivity.
induction H.
apply H1; assumption.

red; intros.
induction H0.
induction H0.
induction H0.
induction H0.
rewrite H2 in H1.
rewrite BBook_N_2coercions_identity in H1.
rewrite H1; assumption.
induction H.
apply H3; assumption.
Qed.

Theorem valid_Ensemble_nat_belonging: forall (s: Ensemble nat) (n:nat), 
  In s n <-> In (Ensemble_BBook_N_of_nat s) (BBook_N_of_nat n).
Proof.
intros s n.
split.

intros.
red; red.
exists n.
intuition.

intros.
induction H.
induction H.
assert (n=x).
apply (proj2 (valid_nat_eq n x)).
assumption.
rewrite H1; assumption.
Qed.

Theorem valid_Ensemble_BBook_N_belonging: forall (s: Ensemble (Ensemble BIG_type)) (n: Ensemble BIG_type), 
  In (Power_finite1 BBook_N) s -> In BBook_N n ->
  (In s n <-> In (Ensemble_nat_of_BBook_N s) (nat_of_BBook_N n)).
Proof.
intros s n H H0.
split.

intros.
red; red.
exists n.
intuition.

intros.
induction H1.
induction H1.
assert (n=x).
assert (In BBook_N x).
induction H; induction H; apply H4; assumption.
apply (proj2 (valid_BBook_eq n x H0 H3)).
assumption.
rewrite H3; assumption.
Qed.

(* minimum *)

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

Definition Ensemble_BBook_N_of_nat2 :=
  lambda (Power_set (Full_set nat))
  (fun s => (fun x => exists y, In s y /\ x = BBook_N_of_nat y)).

Theorem Ensemble_BBook_N_of_nat2_applicable: 
  forall (s: Ensemble nat), 
  In (partial_function (Power_set (Full_set nat)) (Power_set BBook_N)) Ensemble_BBook_N_of_nat2
/\ In (domain Ensemble_BBook_N_of_nat2) s.
Proof.
intros s.
split.
assert (In (total_function (Power_set (Full_set nat)) (Power_set BBook_N)) Ensemble_BBook_N_of_nat2).
unfold Ensemble_BBook_N_of_nat2; apply lambda_is_total.
intros.
constructor.
red; intros.
induction H0.
induction H0.
rewrite H1; apply In_BBook_nat_coercion.
induction H.
assumption.
constructor.
exists (Ensemble_BBook_N_of_nat s).
constructor.
constructor; red; intros; constructor.
apply (Extensionality_Ensembles _ (Ensemble_BBook_N_of_nat s) (fun x => exists y, In s y /\ x = BBook_N_of_nat y)).
split; red; intros.

red.
induction H.
induction H.
exists (nat_of_BBook_N x).
split.
rewrite H0; rewrite nat_2coercions_identity; assumption.
rewrite BBook_N_2coercions_identity.
reflexivity.
rewrite H0; apply In_BBook_nat_coercion.

induction H.
induction H.
rewrite H0.
apply (proj1 (valid_Ensemble_nat_belonging s x0)).
assumption.
Qed.

Theorem Ensemble_BBook_N_of_nat_swap: forall (s: Ensemble nat), 
  Ensemble_BBook_N_of_nat s = app Ensemble_BBook_N_of_nat2 s (Ensemble_BBook_N_of_nat2_applicable s).
Proof.
intros s.
unfold Ensemble_BBook_N_of_nat.
unfold Ensemble_BBook_N_of_nat2.
apply abstract_lambda.
reflexivity.
Qed.


(* 
Theorem Ensemble_nat_coerced_finite: forall (s: Ensemble nat), In (Power_finite1 (Full_set nat)) s ->
  In (Power_finite1 BBook_N) (Ensemble_BBook_N_of_nat s).
Proof.
intros s H.
constructor.
constructor.
replace (Ensemble_BBook_N_of_nat s) with (app Ensemble_BBook_N_of_nat2 s (Ensemble_BBook_N_of_nat2_applicable s)).


left.
red; intros; contradiction.
induction H.

apply 

eapply cardinal_finite.


induction H.
induction H.
induction H.
assert (In (Singleton (Empty_set nat)) (Empty_set nat)).
intuition.
contradiction.
replace(Ensemble_BBook_N_of_nat (Add nat A x)) with (Add (Ensemble BIG_type) (Ensemble_BBook_N_of_nat A) (BBook_N_of_nat x)).
right.
apply 

constructor.
constructor.
right.

apply IHFinite.
red; intros; apply H1.
left; assumption.
intros H3; apply H0.
induction H3.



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
i
(Ensemble_BBook_N_of_nat s ∈ FIN1  (BBook_N))
2: apply In_BBook_N_BBook_min.

rewrite valid_BBook_min.
rewrite <- valid_Ensemble_BBook_N_of_nat.
reflexivity.
induction H.
induction H.
constructor.
constructor.
pattern (Ensemble_BBook_N_of_nat s).

induction H.
assert (In (Singleton (Empty_set nat)) (Empty_set nat)).
intuition.
contradiction.
replace(Ensemble_BBook_N_of_nat (Add nat A x)) with (Add (Ensemble BIG_type) (Ensemble_BBook_N_of_nat A) (BBook_N_of_nat x)).
right.
apply IHFinite.
red; intros; apply H1.
left; assumption.
intros H3; apply H0.
induction H3.



right.

constructor.

apply Extensionality_Ensembles.

; split.

assert (Ensemble_BBook_N_of_

left.



constructor.
constructor.
apply (BBook_nat_is_finite (Ensemble_BBook_N_of_nat s)).

constructor.
red.

red; red.
unfold Subtract.
constructor.



symmetry; 

Theorem valid_BBook_min: forall (s: Ensemble (Ensemble BIG_type)), In (Power_finite1 BBook_N) s -> 
  BBook_min s = BBook_N_of_nat (Bmin (Ensemble_nat_of_BBook_N s)).

Theorem valid_nat_eq: forall (n m: nat),
n = m <-> (BBook_N_of_nat n) = (BBook_N_of_nat m).

unfold Bmin; apply iota_ind.

intros.
induction H.
apply H0.
split.
apply (proj2 (valid_Ensemble_nat_belonging s (nat_of_BBook_N (BBook_min (Ensemble_BBook_N_of_nat s))))).
rewrite BBook_N_2coercions_identity.
apply BBook_min_in_its_argument.
constructor.
constructor.

red; red.

Theorem valid_Ensemble_nat_belonging: forall (s: Ensemble nat) (n:nat), 
  In s n <-> In (Ensemble_BBook_N_of_nat s) (BBook_N_of_nat n).


apply 




Qed.
*)


(* maximum *)
(* Recursive functions *)
(* natural arithmetics *)
(* Iterate of a relation *)
(* cardinal of a finite set *)
(* transitive closure of a relation *)

