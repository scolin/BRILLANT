
Require Export Binfinite_subsets.
Require Export Arith.

(* This library will just be used for BBook validation purposes:
it does not make sense to use several numeric datatypes when one
is enough. Hence we check the BBook's theorems here but, normally, this library shall
never be used in production *)

(* Natural numbers *)

(* We will use Full_set nat *)

(* B definitions of natural numbers *)

Definition BBook_zero := Setminus BIG BIG.

(* TODO: move this theorem in Bbasic ? *)
Theorem inhabited_BIG: inhabited BIG_type.
Proof.
assert (Inhabited _ (Setminus BIG (Empty_set _))).
apply make_new_approximant.
apply SET_6.
constructor.
left.
red; intros; contradiction.
induction H.
induction H.
exact (inhabits x).
Qed.

Definition BBook_succ :=
  lambda (Power_finite BIG)
    (fun n => Union (Singleton (Bchoice _ inhabited_BIG (Setminus BIG n))) n).

Definition genat :=
  lambda (Power_set (Power_finite BIG))
  (fun s => Union (Singleton BBook_zero) (image BBook_succ s)).

Definition BBook_N := Bfix (Power_finite BIG) genat.

(* Peano 1*)
Theorem BBook_zero_in_N: In BBook_N BBook_zero.
Proof.
constructor.
constructor.
intros.
induction H.
apply H.
unfold genat; apply abstract_lambda.
left; intuition.
Qed.

Theorem BBook_succ_applicable: forall (n: Ensemble BIG_type), In BBook_N n -> In (partial_function (Power_finite BIG) (Power_finite BIG)) BBook_succ /\ In (domain BBook_succ) n.
Proof.
intros.
split.
repeat (constructor).
red; intros.
induction H0.
constructor; [ assumption | ].
rewrite H1.
apply finite_union.
constructor.
constructor.
(* TODO: a theorem for finitude of a singleton *)
replace (Singleton (Bchoice _ inhabited_BIG (Setminus BIG x))) with (Add _ (Empty_set _) (Bchoice _ inhabited_BIG (Setminus BIG x))).
apply Add_preserves_Finite; left.
rewrite (Empty_set_zero'); reflexivity.
red; intros z H2.
constructor.
assumption.
intros.
inversion H0; inversion H1.
rewrite H5; rewrite H9; reflexivity.
constructor.
exists (Union (Singleton (Bchoice _ inhabited_BIG (Setminus BIG n))) n).
constructor; [ | reflexivity ].
induction H.
induction H.
apply H.
assert (In (total_function (Power_set (Power_finite BIG)) (Power_set (Power_finite BIG))) genat).
unfold genat; apply lambda_is_total.
intros x0 H0; constructor; red; intros z H1.
induction H1.
induction H1.
unfold BBook_zero; rewrite (empty_set_1 _ BIG).
constructor.
left.
red; intros; contradiction.
induction H1.
induction H1.
inversion H2.
rewrite H6.
apply finite_union.
constructor.
constructor.
replace (Singleton (Bchoice _ inhabited_BIG (Setminus BIG x1))) with (Add _ (Empty_set _) (Bchoice _ inhabited_BIG (Setminus BIG x1))).
apply Add_preserves_Finite; left.
rewrite (Empty_set_zero'); reflexivity.
red; intros z H7; constructor.
assumption.
assert (In (partial_function (Power_set (Power_finite BIG)) (Power_set (Power_finite BIG))) genat /\ In (domain genat) (Power_finite BIG)).
split.
induction H0; assumption.
constructor.
exists (Union (Singleton BBook_zero) (image BBook_succ (Power_finite BIG))).
constructor.
constructor; intuition.
reflexivity.
exists H1.
(* TODO: hmmm, there are some repetitive steps, but I fail at spotting them *)
unfold genat in H1 |- *.
apply abstract_lambda.
red; intros z H2.
induction H2.
induction H2.
unfold BBook_zero; rewrite (empty_set_1 _ BIG).
constructor.
left.
red; intros; contradiction.
induction H2.
induction H2.
inversion H3.
rewrite H7.
apply finite_union.
constructor.
constructor.
replace (Singleton (Bchoice _ inhabited_BIG (Setminus BIG x0))) with (Add _ (Empty_set _) (Bchoice _ inhabited_BIG (Setminus BIG x0))).
apply Add_preserves_Finite; left.
rewrite (Empty_set_zero'); reflexivity.
red; intros z H8; constructor.
assumption.
Qed.

(* Peano 2*)
Theorem BBook_succ_in_N: forall (n: Ensemble BIG_type) (H:In BBook_N n), In BBook_N (app BBook_succ n (BBook_succ_applicable n H)).
Proof.
intros n H.
constructor.
constructor.
intros.
induction H0.
apply H0.
unfold genat.
unfold BBook_succ.
apply abstract_lambda.
apply abstract_lambda.
right.
red; apply image_intro with n.
split.
induction H.
induction H.
apply H.
exists x; assumption.
constructor; [ | reflexivity ].
induction H.
induction H.
apply H.
assert (In (partial_function (Power_set (Power_finite BIG)) (Power_set (Power_finite BIG))) genat /\ In (domain genat) (Power_finite BIG)).
inversion x.
split; [ intuition | ].
constructor; exists (Union (Singleton BBook_zero) (image BBook_succ (Power_finite BIG))).
constructor.
constructor; intuition.
reflexivity.
exists H1.
assert (In (Power_set (Power_finite BIG)) (app genat (Power_finite BIG) H1)).
apply application_in_codomain.
induction H2; assumption.
Qed.

(* Peano 5*)
Theorem BBook_principle_of_mathematical_induction: forall (P: (Ensemble BIG_type) -> Prop),
  P (BBook_zero) ->
  (forall (n: Ensemble BIG_type) (H: (In BBook_N n)), (P n) -> (P (app BBook_succ n (BBook_succ_applicable _ H)))) ->
  (forall (n: Ensemble BIG_type), In BBook_N n -> (P n)).
Proof.
intros P H H0 n H1.
apply first_special_case_theorem with (Ensemble BIG_type) (Power_finite BIG) BBook_zero BBook_succ genat.
unfold BBook_zero.
rewrite (empty_set_1 _ BIG).
constructor.
left.
intros z H2; contradiction.
unfold BBook_succ; apply lambda_is_total.
intros x H2.
apply finite_union.
constructor.
constructor.
replace (Singleton (Bchoice _ inhabited_BIG (Setminus BIG x))) with (Add _ (Empty_set _) (Bchoice _ inhabited_BIG (Setminus BIG x))).
apply Add_preserves_Finite; left.
rewrite (Empty_set_zero'); reflexivity.
red; intros z H3.
constructor.
assumption.
reflexivity.
assumption.
intros x H2.
assert (In BBook_N x); intuition.
generalize (H0 x H3 H5); intros.
exists (BBook_succ_applicable x H3); assumption.
assumption.
Qed.

Definition BBook_one:= app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N).

Definition BBook_N1:= Setminus BBook_N (Singleton BBook_zero).

Definition BBook_pred := range_restriction (inverse BBook_succ) BBook_N.

Theorem Add_of_Union: forall (S: Type) (s: Ensemble S) (x: Ensemble S) (inhabited_s: inhabited S),
Union x (Singleton (Bchoice S inhabited_s (Setminus s x))) = Add S x (Bchoice S inhabited_s (Setminus s x)).
Proof.
intros S s x inhabited_s.
apply Extensionality_Ensembles; split.

intros z H.
induction H.
left; assumption.
right; assumption.

intros z H.
induction H.
left; assumption.
right; assumption.
Qed.

(* Peano 3 *)
Theorem BBook_succ_is_not_BBook_zero: forall (n: Ensemble BIG_type) (H: In BBook_N n), app BBook_succ n (BBook_succ_applicable n H) <> BBook_zero.
Proof.
intros n H.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative.
rewrite Add_of_Union.
unfold BBook_zero; rewrite empty_set_1.
apply Add_not_Empty.
Qed.


(* Definition of inequalities over natural numbers *)

Definition BBook_le (n: Ensemble BIG_type) (m: Ensemble BIG_type) := Included n m.
Definition BBook_lt (n: Ensemble BIG_type) (m: Ensemble BIG_type) := n <> m /\ Included n m.
Definition BBook_ge (n: Ensemble BIG_type) (m: Ensemble BIG_type) := BBook_le m n.
Definition BBook_gt (n: Ensemble BIG_type) (m: Ensemble BIG_type) := BBook_lt m n.

(* TODO: move this theorem elsewhere (where Setminus is, I think) *)
Theorem chosen_not_in_setminus: forall (S: Type) (s: Ensemble S) (x: Ensemble S) (inhabited_S: inhabited S),
~(Setminus s x = (Empty_set S)) -> ~(In x (Bchoice S inhabited_S (Setminus s x))).
Proof.
intros S s x inhabited_S H.
unfold Bchoice; apply epsilon_ind.
assert (Inhabited S (Setminus s x)).
apply not_empty_Inhabited; assumption.
induction H0.
exists x0; assumption.
intros x0 H0.
induction H0; assumption.
Qed.

Theorem BIG_chosen_not_in_setminus: forall (x: Ensemble BIG_type), Finite x -> ~(In x (Bchoice BIG_type inhabited_BIG (Setminus BIG x))).
Proof.
intros x H.
apply chosen_not_in_setminus.
apply Inhabited_not_empty.
apply make_new_approximant.
apply SET_6.
constructor.
assumption.
red; intros; constructor.
Qed.

Theorem BBook_nat_is_finite: forall (n: Ensemble BIG_type), In BBook_N n -> Finite n.
Proof.
intros n H.
apply BBook_principle_of_mathematical_induction.

unfold BBook_zero; rewrite empty_set_1; left.
intros n0 H0 H1.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative.
rewrite Add_of_Union.
right.
assumption.
unfold Bchoice; apply epsilon_ind.
assert (Inhabited _ (Setminus BIG n0)).
apply make_new_approximant.
apply SET_6.
constructor; [ assumption | red; intros; constructor].
induction H2.
exists x; assumption.
intros.
induction H2; assumption.
assumption.
Qed.

Theorem BBook_lt_succ: forall (m: Ensemble BIG_type) (H: In BBook_N m), BBook_lt m (app BBook_succ m (BBook_succ_applicable m H)).
Proof.
intros m H.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative.
rewrite Add_of_Union.
unfold BBook_lt.
split.
intros H0.
assert (Same_set _ m (Add BIG_type m (Bchoice BIG_type inhabited_BIG (Setminus BIG m)))).
rewrite <- H0; intuition.
induction H1.
assert (exists x, In (Add BIG_type m (Bchoice BIG_type inhabited_BIG (Setminus BIG m))) x /\ ~(In m x)).
exists (Bchoice BIG_type inhabited_BIG (Setminus BIG m)).
split.
right; intuition.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite; assumption.
generalize H3.
apply all_not_not_ex.
intros n.
intuition.
red; intros; left; assumption.
Qed.


Theorem preliminary_to_trichotomy1: forall (m: Ensemble BIG_type)
  (in_N_m: In BBook_N m),
  (forall (n: Ensemble BIG_type) (in_N_n:In BBook_N n), BBook_lt n m -> BBook_le (app BBook_succ n (BBook_succ_applicable n in_N_n)) m) ->
  (forall (n: Ensemble BIG_type), In BBook_N n -> ((BBook_le n m) \/ (BBook_le (app BBook_succ m (BBook_succ_applicable m in_N_m)) n))).
Proof.
intros m H H0.
intros n H1.
pattern n.
apply BBook_principle_of_mathematical_induction.

left.
unfold BBook_le; unfold BBook_zero; rewrite empty_set_1; red; intros; contradiction.

intros n0 H2.
intros H3.
induction H3.
assert (BBook_lt n0 m \/ n0 = m).
unfold BBook_lt; unfold BBook_le in H3.
assert (n0 = m \/ (n0 <> m /\ Included n0 m)).
assert (~n0 <> m \/ (n0 <> m /\ Included n0 m)).
apply imply_to_or.
intuition.
induction H4.
left; apply NNPP; assumption.
right; assumption.
intuition.
induction H4.
left.
induction H4.
apply H0.
unfold BBook_lt; intuition.
right.
unfold BBook_succ; do 2 (apply abstract_lambda).
unfold BBook_le; rewrite H4; intuition.
right.
assert (BBook_lt n0 (app BBook_succ n0 (BBook_succ_applicable n0 H2))).
apply BBook_lt_succ.
unfold BBook_le in H3 |- *.
unfold BBook_lt in H4.
induction H4.
apply inclusion_transitivity with n0; assumption.

assumption.
Qed.

Theorem preliminary_to_trichotomy2: forall (m: Ensemble BIG_type),
  In BBook_N m ->
  (forall (n: Ensemble BIG_type) (in_N_n:In BBook_N n), BBook_lt n m -> BBook_le (app BBook_succ n (BBook_succ_applicable n in_N_n)) m).
Proof.
intros m H.
pattern m.
apply BBook_principle_of_mathematical_induction.

intros n in_N_n H0.
unfold BBook_lt in H0.
induction H0.
assert (n = Empty_set BIG_type).
apply less_than_empty.
rewrite <- (empty_set_1 BIG_type BIG).
unfold BBook_zero in H1; assumption.
assert (n <> Empty_set _).
rewrite <- (empty_set_1 BIG_type BIG).
unfold BBook_zero in H1; assumption.
contradiction.

intros n in_N_n H1.
intros n0 in_N_n0 H2.
(* SC: automatic renaming of Coq makes following the BBook a bit difficult *)
assert ((BBook_le n0 n) \/ (BBook_le (app BBook_succ n (BBook_succ_applicable n in_N_n)) n0)).
apply preliminary_to_trichotomy1.
intros.
apply H1; assumption.
assumption.
induction H0.
assert (BBook_lt n0 n \/ n0 = n).
(* SC: hop, copy/paste from the proof above *)
unfold BBook_lt; unfold BBook_le in H0.
assert (n0 = n \/ (n0 <> n /\ Included n0 n)).
assert (~n0 <> n \/ (n0 <> n /\ Included n0 n)).
apply imply_to_or.
intuition.
induction H3.
left; apply NNPP; assumption.
right; assumption.
intuition.
induction H3.
generalize (H1 n0 in_N_n0 H3).
intros.
unfold BBook_le; apply inclusion_transitivity with n.
unfold BBook_le in H4; assumption.
unfold BBook_succ; apply abstract_lambda.
red; intros; right; assumption.
unfold BBook_succ; do 2 (apply abstract_lambda).
rewrite H3; unfold BBook_le; intuition.
unfold BBook_lt in H2.
unfold BBook_le in H0 |- *.
induction H2.
assert (n0 = (app BBook_succ n (BBook_succ_applicable n in_N_n))).
apply Extensionality_Ensembles; constructor; intuition.
contradiction.

assumption.
Qed.

Theorem BBook_N_inequality_trichotomy: forall (m n: Ensemble BIG_type), In (times BBook_N BBook_N) (m,n) -> (BBook_lt n m \/ n = m \/ BBook_lt m n).
intros m n H.
assert (~(n<>m) \/ (BBook_lt n m) \/ BBook_lt m n).
apply imply_to_or.
intros.
unfold BBook_lt.
assert (Included n m \/ Included m n).
inversion H.
assert (BBook_le n m \/ BBook_le (app BBook_succ m (BBook_succ_applicable m H3)) n).
apply preliminary_to_trichotomy1.
intros.
apply preliminary_to_trichotomy2; assumption.
assumption.
unfold BBook_le in H5; induction H5.
left; assumption.
right.
red; intros; apply H5.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union.
left; assumption.
intuition.
unfold BBook_lt in * |- *.
induction H0.
right; left; apply NNPP; assumption.
induction H0.
left; assumption.
right; right; assumption.
Qed.

(* Peano 4 *)
(* SC: error - typo for peano 4 ? m is missing in the forall *)
Theorem BBook_succ_injective: forall (n m: Ensemble BIG_type)
  (in_N_n: In BBook_N n) (in_N_m: In BBook_N m),
  (app BBook_succ n (BBook_succ_applicable n in_N_n) = app BBook_succ m (BBook_succ_applicable m in_N_m)) ->
  n = m.
Proof.
intros n m In_N_n In_N_m.
unfold BBook_succ.
do 2 (apply abstract_lambda).
intros.
apply (proj2 (contraposition_1 ((Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n)=(Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG m))) m)) (n=m))); [ | assumption ].
intros.
assert (In (times BBook_N BBook_N) (n,m)); [ constructor; assumption | ].
generalize (BBook_N_inequality_trichotomy n m H1); intros.
induction H2.
(* SC: another weirdness with dependent hypotheses *)
assert (In BBook_N n); [ exact In_N_n | ].
assert (In BBook_N m); [ exact In_N_m | ].
assert (BBook_le (app BBook_succ m (BBook_succ_applicable m H4)) n).
apply preliminary_to_trichotomy2; assumption.
unfold BBook_le in H5.
assert (Included (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG m))) m) n).
assert ((Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG m))) m) = (app BBook_succ m (BBook_succ_applicable m H4))).
unfold BBook_succ; apply abstract_lambda; reflexivity.
rewrite H6.
assumption.
intros H7.
rewrite <- H7 in H6.
generalize H6.
unfold Included; apply ex_not_not_all.
exists (Bchoice BIG_type inhabited_BIG (Setminus BIG n)).
apply (proj2 (de_Morgan_not_implies_and
 (In (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n) (Bchoice BIG_type inhabited_BIG (Setminus BIG n)))
 (In n (Bchoice BIG_type inhabited_BIG (Setminus BIG n)))
)).
split.
left; intuition.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite; assumption.

induction H2.
assert (n=m); [ rewrite H2; reflexivity | ].
contradiction.

assert (In BBook_N n); [ exact In_N_n | ].
assert (In BBook_N m); [ exact In_N_m | ].
assert (BBook_le (app BBook_succ n (BBook_succ_applicable n H3)) m).
apply preliminary_to_trichotomy2; assumption.
unfold BBook_le in H5.
assert (Included (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n) m).
assert ((Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n) = (app BBook_succ n (BBook_succ_applicable n H3))).
unfold BBook_succ; apply abstract_lambda; reflexivity.
rewrite H6.
assumption.
intros H7.
rewrite  H7 in H6.
generalize H6.
unfold Included; apply ex_not_not_all.
exists (Bchoice BIG_type inhabited_BIG (Setminus BIG m)).
apply (proj2 (de_Morgan_not_implies_and
 (In (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG m))) m) (Bchoice BIG_type inhabited_BIG (Setminus BIG m)))
 (In m (Bchoice BIG_type inhabited_BIG (Setminus BIG m)))
)).
split.
left; intuition.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite; assumption.
Qed.


(* Coercions from BBook_N to nat and conversely *)

Theorem inhabited_nat: inhabited nat.
Proof.
exact (inhabits 0%nat).
Qed.

Definition Bcardinal (S: Type) (s: Ensemble S) :=
iota _ inhabited_nat (fun n => cardinal S s n).

Definition nat_of_BBook_N (n: Ensemble BIG_type) := Bcardinal BIG_type n.

Theorem inhabited_Ensemble_BIG_type: inhabited (Ensemble BIG_type).
Proof.
exact (inhabits (Empty_set BIG_type)).
Qed.

Definition BBook_N_of_nat (n: nat) :=
iota (Ensemble BIG_type) inhabited_Ensemble_BIG_type (fun s => In BBook_N s /\ cardinal BIG_type s n).


(* SC: left for reference, this definition does not work because the introduced "choice"
is not necessarily the same as the choice done to build BBook_N. Which has me to a
remark: the "choice" function works here because it chooses consistently, i.e. we can prove
n = m -> Bchoice n = Bchoice m because the "choice" is done the same way on the
two sides of the equality. Is this definition of choice more "valid" than a non-consistent choice ?
*)

Fixpoint BBook_N_of_nat2 (n: nat) :=
match n with
| 0%nat => Setminus BIG BIG
| (S m) =>
   let B_m := BBook_N_of_nat2 m in
   Union B_m (Singleton (Bchoice _ inhabited_BIG (Setminus BIG B_m)))
end.


Theorem BBook_zero_nat_zero: BBook_zero = BBook_N_of_nat 0.
Proof.
unfold BBook_zero.
rewrite (empty_set_1 _ BIG).
unfold BBook_N_of_nat.
apply iota_ind.
intros.
induction H.
symmetry; apply cardinalO_empty; intuition.
exists (Empty_set BIG_type).
split.
split.
constructor.
constructor.
intros.
induction H.
apply H.
unfold genat; apply abstract_lambda.
left; unfold BBook_zero; rewrite empty_set_1; intuition.
left.
intros.
symmetry; apply cardinalO_empty; intuition.
Qed.


Theorem BBook_zero_nat_zero2: BBook_zero = BBook_N_of_nat2 0.
Proof.
simpl.
reflexivity.
Qed.


Theorem nat_zero_BBook_zero: 0%nat = (nat_of_BBook_N BBook_zero).
Proof.
unfold BBook_zero; rewrite (empty_set_1 _ BIG).
unfold nat_of_BBook_N.
unfold Bcardinal.
apply iota_ind.
intros.
induction H.
symmetry; apply H0.
left.
exists 0%nat.
split.
left.
intros.
apply cardinal_unicity with BIG_type (Empty_set BIG_type).
left.
assumption.
Qed.

Theorem BBook_zero_cardinality: cardinal BIG_type BBook_zero (nat_of_BBook_N BBook_zero).
Proof.
rewrite <- nat_zero_BBook_zero.
unfold BBook_zero; rewrite empty_set_1; left.
Qed.

Theorem BBook_succ_cardinality: forall (n: Ensemble BIG_type),
  In BBook_N n ->
  cardinal BIG_type n (nat_of_BBook_N n) ->
  cardinal BIG_type (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n) (S (nat_of_BBook_N n)).
Proof.
intros n H H0.
rewrite Union_commutative; rewrite Add_of_Union.
right.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
assumption.
Qed.

Theorem BBook_N_cardinal_matches_coercion: forall (n: Ensemble BIG_type),
  In BBook_N n ->
  cardinal BIG_type n (nat_of_BBook_N n).
Proof.
intros n H.
pattern n.
apply BBook_principle_of_mathematical_induction.

apply BBook_zero_cardinality.
intros n0 H0 H1.
unfold BBook_succ; apply abstract_lambda.
unfold nat_of_BBook_N; unfold Bcardinal; apply iota_ind.
intros.
induction H2.
assumption.
exists (S (nat_of_BBook_N n0)).
split.
apply BBook_succ_cardinality; assumption.
intros.
apply cardinal_unicity with BIG_type (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n0))) n0).
apply BBook_succ_cardinality; assumption.
assumption.
assumption.
Qed.

Theorem BBook_natural_unicity: forall (n: Ensemble BIG_type), In BBook_N n ->
forall (m: Ensemble BIG_type) (card: nat), In BBook_N m -> cardinal BIG_type n card ->cardinal BIG_type m card -> m = n.
Proof.
intros n H.
pattern n.
apply BBook_principle_of_mathematical_induction.

intros m card H0 H1.
pattern m.
apply BBook_principle_of_mathematical_induction.
reflexivity.
unfold BBook_succ.
intros n0 H2 H3.
apply abstract_lambda.
intros H4.
assert (card > 0).
apply inh_card_gt_O with BIG_type (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n0))) n0).
rewrite Union_commutative; rewrite Add_of_Union.
apply Inhabited_add.
assumption.
assert (card = 0).
symmetry; apply cardinal_Empty with BIG_type.
unfold BBook_zero in H1; rewrite empty_set_1 in H1; assumption.
induction H5.
assert (0 <> 1).
apply O_S.
assert (0 = 1); [ rewrite H6; reflexivity | contradiction ].
assert (0 <> (S m0)); [ apply O_S | ].
assert (0 = S m0); [ rewrite H6; reflexivity | contradiction ].
assumption.

intros n0 H0 H1.
intros m card H2.
unfold BBook_succ; apply abstract_lambda.
intros H3.
pattern m.
apply BBook_principle_of_mathematical_induction.
intros.
assert (card > 0).
apply inh_card_gt_O with BIG_type (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n0))) n0).
rewrite Union_commutative; rewrite Add_of_Union.
apply Inhabited_add.
assumption.
assert (card = 0).
symmetry; apply cardinal_Empty with BIG_type.
unfold BBook_zero in H4; rewrite empty_set_1 in H4; assumption.
induction H5.
assert (0 <> 1).
apply O_S.
assert (0 = 1); [ rewrite H6; reflexivity | contradiction ].
assert (0 <> (S m0)); [ apply O_S | ].
assert (0 = S m0); [ rewrite H6; reflexivity | contradiction ].
intros n1 H4 H5.
unfold BBook_succ; apply abstract_lambda.
intros H6.
assert (n1 = n0).
apply H1 with (pred card).
assumption.
replace n0 with (Subtract _ (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n0))) n0) (Bchoice BIG_type inhabited_BIG (Setminus BIG n0))).
apply card_soustr_1.
assumption.
intuition.
unfold Subtract.
apply Extensionality_Ensembles; split; red; intros.
induction H7.
induction H7.
contradiction.
assumption.
red.
constructor.
right; assumption.
unfold Bchoice.
apply epsilon_ind.
assert (Inhabited _ (Setminus BIG n0)).
apply make_new_approximant.
apply SET_6.
constructor.
apply BBook_nat_is_finite; assumption.
red; intros; constructor.
induction H8.
exists x0; assumption.
intros.
induction H8.
intros H10; induction H10; contradiction.
(* TODO: Hmmm, some copy/paste again ? *)
replace n1 with (Subtract _ (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n1))) n1) (Bchoice BIG_type inhabited_BIG (Setminus BIG n1))).
apply card_soustr_1.
assumption.
intuition.
unfold Subtract.
apply Extensionality_Ensembles; split; red; intros.
induction H7.
induction H7.
contradiction.
assumption.
red.
constructor.
right; assumption.
unfold Bchoice.
apply epsilon_ind.
assert (Inhabited _ (Setminus BIG n1)).
apply make_new_approximant.
apply SET_6.
constructor.
apply BBook_nat_is_finite; assumption.
red; intros; constructor.
induction H8.
exists x0; assumption.
intros.
induction H8.
intros H10; induction H10; contradiction.
rewrite H7; reflexivity.
assumption.

assumption.
Qed.

Theorem BBook_succ_nat_S: forall (n: Ensemble BIG_type) (H:In BBook_N n), app BBook_succ n (BBook_succ_applicable n H) = BBook_N_of_nat (S (nat_of_BBook_N n)).
Proof.
intros n H.
unfold BBook_succ.
apply abstract_lambda.
pattern n.
apply BBook_principle_of_mathematical_induction.

unfold BBook_N_of_nat.
apply iota_ind.
intros.
induction H0.
symmetry; apply H1.
split.
generalize (BBook_succ_in_N BBook_zero (BBook_zero_in_N)); intros.
assert (
  (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N))
= (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG BBook_zero))) BBook_zero)).
unfold BBook_succ; apply abstract_lambda; reflexivity.
rewrite <- H3; assumption.
apply BBook_succ_cardinality.
apply BBook_zero_in_N.
apply BBook_zero_cardinality.
exists (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)).
split.
split.
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
apply BBook_succ_cardinality.
apply BBook_zero_in_N.
apply BBook_zero_cardinality.
intros.
generalize (BBook_N_inequality_trichotomy (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)) x').
intros.
assert (In (times BBook_N BBook_N) ((app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)),x')).
split.
apply BBook_succ_in_N; intuition.
intuition.
generalize (H1 H2); clear H1.
intros.
induction H1.
apply BBook_natural_unicity with (S (nat_of_BBook_N BBook_zero)).
intuition.
apply BBook_succ_in_N.
intuition.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union.
right.
apply BBook_zero_cardinality.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply BBook_zero_in_N.
induction H1.
rewrite H1; reflexivity.
apply BBook_natural_unicity with (S (nat_of_BBook_N BBook_zero)).
intuition.
apply BBook_succ_in_N.
intuition.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union.
right.
apply BBook_zero_cardinality.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply BBook_zero_in_N.

intros n0 H0 H1.

unfold BBook_N_of_nat.
apply iota_ind.
intros.
induction H2.
symmetry; apply H3.
split.
assert (In BBook_N (app BBook_succ n0 (BBook_succ_applicable n0 H0))).
apply BBook_succ_in_N.
generalize (BBook_succ_in_N (app BBook_succ n0 (BBook_succ_applicable n0 H0)) H4); intros.
assert (
  (app BBook_succ  (app BBook_succ n0 (BBook_succ_applicable n0 H0)) (BBook_succ_applicable (app BBook_succ n0 (BBook_succ_applicable n0 H0)) H4))
= (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG (app BBook_succ n0 (BBook_succ_applicable n0 H0))))) (app BBook_succ n0 (BBook_succ_applicable n0 H0)))).
unfold BBook_succ; apply abstract_lambda; reflexivity.
rewrite <- H6; assumption.
apply BBook_succ_cardinality.
apply BBook_succ_in_N.
apply BBook_N_cardinal_matches_coercion.
apply BBook_succ_in_N.
assert (In BBook_N (app BBook_succ n0 (BBook_succ_applicable n0 H0))).
apply BBook_succ_in_N.
exists (app BBook_succ  (app BBook_succ n0 (BBook_succ_applicable n0 H0)) (BBook_succ_applicable (app BBook_succ n0 (BBook_succ_applicable n0 H0)) H2)).
split.
split.
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
apply BBook_succ_cardinality.
apply BBook_succ_in_N.
apply BBook_N_cardinal_matches_coercion.
apply BBook_succ_in_N.
intros.
generalize (BBook_N_inequality_trichotomy  (app BBook_succ  (app BBook_succ n0 (BBook_succ_applicable n0 H0)) (BBook_succ_applicable (app BBook_succ n0 (BBook_succ_applicable n0 H0)) H2)) x').
intros.
assert (In (times BBook_N BBook_N) ((app BBook_succ  (app BBook_succ n0 (BBook_succ_applicable n0 H0)) (BBook_succ_applicable (app BBook_succ n0 (BBook_succ_applicable n0 H0)) H2)),x')).
split.
apply BBook_succ_in_N; intuition.
intuition.
generalize (H4 H5); clear H4.
intros.
induction H4.
apply BBook_natural_unicity with (S (nat_of_BBook_N (app BBook_succ n0 (BBook_succ_applicable n0 H0)) )).
intuition.
apply BBook_succ_in_N.
intuition.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union.
right.
apply BBook_N_cardinal_matches_coercion.
apply BBook_succ_in_N.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply BBook_succ_in_N.
induction H4.
rewrite H4; reflexivity.
apply BBook_natural_unicity with (S (nat_of_BBook_N (app BBook_succ n0 (BBook_succ_applicable n0 H0)))).
intuition.
apply BBook_succ_in_N.
intuition.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union.
right.
apply BBook_N_cardinal_matches_coercion.
apply BBook_succ_in_N.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply BBook_succ_in_N.

assumption.
Qed.

Theorem identity_1: forall (n: Ensemble BIG_type), In BBook_N n ->
  (BBook_N_of_nat2 (nat_of_BBook_N n)) = n.
Proof.
intros n H.
pattern n.
apply BBook_principle_of_mathematical_induction.

rewrite <- nat_zero_BBook_zero.
rewrite <- BBook_zero_nat_zero2.
reflexivity.

intros n0 H0 H1.
assert (
   (nat_of_BBook_N (app BBook_succ n0 (BBook_succ_applicable n0 H0)))
= (S (nat_of_BBook_N n0))).
unfold BBook_succ; apply abstract_lambda.
unfold nat_of_BBook_N; unfold Bcardinal.
apply iota_ind.
intros.
induction H2.
apply H3.
rewrite Union_commutative; rewrite Add_of_Union.
right.
assert (nat_of_BBook_N n0 =  (iota nat inhabited_nat (fun n1 : nat => cardinal BIG_type n0 n1))).
unfold nat_of_BBook_N; unfold Bcardinal.
reflexivity.
rewrite <- H4.
apply BBook_N_cardinal_matches_coercion.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
assumption.
exists (S (Bcardinal _ n0)).
split.
rewrite Union_commutative; rewrite Add_of_Union.
right.
apply BBook_N_cardinal_matches_coercion.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
assumption.
intros.
apply cardinal_unicity with BIG_type (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n0))) n0).
rewrite Union_commutative; rewrite Add_of_Union.
right.
apply BBook_N_cardinal_matches_coercion.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
assumption.
assumption.
rewrite H2.
simpl.
rewrite H1.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; reflexivity.

assumption.
Qed.


Theorem BBook_succ_nat_S2: forall (n: Ensemble BIG_type) (H:In BBook_N n), app BBook_succ n (BBook_succ_applicable n H) = BBook_N_of_nat2 (S (nat_of_BBook_N n)).
Proof.
intros n H.
simpl.
unfold BBook_succ; apply abstract_lambda.
pattern n.
apply BBook_principle_of_mathematical_induction.

rewrite <- nat_zero_BBook_zero.
rewrite <- BBook_zero_nat_zero2.
rewrite Union_commutative; reflexivity.

intros n0 H0 H1.
rewrite identity_1.
rewrite Union_commutative; reflexivity.
apply BBook_succ_in_N.

assumption.
Qed.

(*SC: The version type-dependent on the belonging of n in BBook_N
is hard on Coq's tactics :-/ *)
Theorem BBook_succ_nat_S_nondependent: forall (n: Ensemble BIG_type),
  In BBook_N n ->
  Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n =
  BBook_N_of_nat (S (nat_of_BBook_N n)).
Proof.
intros n H.
generalize (BBook_succ_nat_S n H); intros.
rewrite <- H0.
unfold BBook_succ; apply abstract_lambda; reflexivity.
Qed.

Theorem BBook_succ_nat_S2_nondependent: forall (n: Ensemble BIG_type),
  In BBook_N n ->
  Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG n))) n =
  BBook_N_of_nat2 (S (nat_of_BBook_N n)).
Proof.
intros n H.
generalize (BBook_succ_nat_S2 n H); intros.
rewrite <- H0.
unfold BBook_succ; apply abstract_lambda; reflexivity.
Qed.

Theorem In_BBook_nat_coercion: forall (n: nat), In BBook_N (BBook_N_of_nat n).
Proof.
intros n.
unfold BBook_N_of_nat.
apply iota_ind.
intros.
induction H.
intuition.
induction n.

exists BBook_zero.
split.
split.
apply BBook_zero_in_N.
unfold BBook_zero; rewrite empty_set_1; left.
intros.
apply BBook_natural_unicity with 0.
intuition.
apply BBook_zero_in_N.
intuition.
unfold BBook_zero; rewrite empty_set_1; left.

induction IHn.
induction H.
induction H.
exists (app BBook_succ x (BBook_succ_applicable x H)).
split.
split.
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite; assumption.
intros.
apply BBook_natural_unicity with (S n).
intuition.
apply BBook_succ_in_N.
intuition.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite; assumption.
Qed.

Theorem In_BBook_nat_coercion2: forall (n: nat), In BBook_N (BBook_N_of_nat2 n).
Proof.
intros n.
induction n.

simpl; apply BBook_zero_in_N.

simpl.
replace (
  Union (BBook_N_of_nat2 n)
(Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG (BBook_N_of_nat2 n)))))
with
  (app BBook_succ (BBook_N_of_nat2 n) (BBook_succ_applicable (BBook_N_of_nat2 n) IHn)).
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; reflexivity.
Qed.

Theorem nat_cardinal_matches_coercion: forall (n:nat), cardinal BIG_type (BBook_N_of_nat n) n.
Proof.
intros n.
induction n.

unfold BBook_N_of_nat.
apply iota_ind.
intros.
induction H.
intuition.
exists (Empty_set BIG_type).
split.
split.
rewrite <- (empty_set_1 _ BIG).
apply BBook_zero_in_N.
left.
intros.
symmetry; apply cardinalO_empty.
intuition.

unfold BBook_N_of_nat; apply iota_ind.
intros.
induction H.
intuition.
assert (In BBook_N (BBook_N_of_nat n)).
apply In_BBook_nat_coercion.
exists (app BBook_succ (BBook_N_of_nat n) (BBook_succ_applicable (BBook_N_of_nat n) H)).
split.
split.
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
intros.
apply BBook_natural_unicity with (S n).
intuition.
apply BBook_succ_in_N.
intuition.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
Qed.

Theorem nat_S_BBook_succ: forall (n: nat),
(S n) =
(nat_of_BBook_N (app BBook_succ (BBook_N_of_nat n) (BBook_succ_applicable (BBook_N_of_nat n) (In_BBook_nat_coercion n)))).
Proof.
intros.
induction n.

unfold BBook_succ; apply abstract_lambda.
unfold nat_of_BBook_N; unfold Bcardinal.
apply iota_ind.
intros.
induction H.
symmetry; apply H0.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
exists (S O).
split.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
intros.
assert (In BBook_N (BBook_N_of_nat 0)).
apply In_BBook_nat_coercion.
apply cardinal_unicity with BIG_type (app BBook_succ (BBook_N_of_nat 0) (BBook_succ_applicable (BBook_N_of_nat 0) H0)).
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
unfold BBook_succ; apply abstract_lambda.
assumption.

unfold BBook_succ; apply abstract_lambda.
unfold nat_of_BBook_N; unfold Bcardinal.
apply iota_ind.
intros.
induction H.
symmetry; apply H0.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
exists (S (S n)).
split.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
intros.
assert (In BBook_N (BBook_N_of_nat (S n))).
apply In_BBook_nat_coercion.
apply cardinal_unicity with BIG_type (app BBook_succ (BBook_N_of_nat (S n)) (BBook_succ_applicable (BBook_N_of_nat (S n)) H0)).
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion.
unfold BBook_succ; apply abstract_lambda.
assumption.
Qed.

Theorem nat_cardinal_matches_coercion2: forall (n:nat), cardinal BIG_type (BBook_N_of_nat2 n) n.
Proof.
intros n.
induction n.

simpl; rewrite empty_set_1; left.

simpl.
rewrite Add_of_Union; right.
assumption.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion2.
Qed.

Theorem identity_2: forall (n: nat), (nat_of_BBook_N (BBook_N_of_nat2 n)) = n.
Proof.
intros n.
induction n.

simpl.
rewrite empty_set_1.
unfold nat_of_BBook_N; unfold Bcardinal.
apply iota_ind.
intros.
induction H.
apply H0; left.
exists 0.
split.
left.
intros.
apply cardinal_unicity with BIG_type (Empty_set BIG_type).
left.
assumption.

simpl.
unfold nat_of_BBook_N; unfold Bcardinal.
apply iota_ind.
intros.
induction H.
apply H0.
rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion2.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion2.
exists (S n).
split.
rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion2.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion2.
intros.
apply cardinal_unicity with BIG_type (Union (BBook_N_of_nat2 n)
(Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG (BBook_N_of_nat2 n))))
).
rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion2.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion2.
assumption.
Qed.

Theorem nat_S_BBook_succ2: forall (n: nat),
(S n) =
(nat_of_BBook_N (app BBook_succ (BBook_N_of_nat2 n) (BBook_succ_applicable (BBook_N_of_nat2 n) (In_BBook_nat_coercion2 n)))).
Proof.
intros.
induction n.

unfold BBook_succ; apply abstract_lambda.
rewrite <- BBook_zero_nat_zero2.
apply cardinal_unicity with BIG_type (app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)).
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
unfold BBook_zero; rewrite empty_set_1; left.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply BBook_zero_in_N.
unfold BBook_succ; apply abstract_lambda.
apply BBook_N_cardinal_matches_coercion.
replace (Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG BBook_zero))) BBook_zero) with
(app BBook_succ BBook_zero (BBook_succ_applicable BBook_zero BBook_zero_in_N)).
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
reflexivity.

unfold BBook_succ; apply abstract_lambda.
rewrite BBook_succ_nat_S2_nondependent.
apply cardinal_unicity with BIG_type
(app BBook_succ (BBook_N_of_nat2 (S n)) (BBook_succ_applicable (BBook_N_of_nat2 (S n)) (In_BBook_nat_coercion2 (S n)))).
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; rewrite Add_of_Union; right.
apply nat_cardinal_matches_coercion2.
apply BIG_chosen_not_in_setminus.
apply BBook_nat_is_finite.
apply In_BBook_nat_coercion2.
replace (BBook_N_of_nat2 (S (nat_of_BBook_N (BBook_N_of_nat2 (S n))))) with
  (app BBook_succ (BBook_N_of_nat2 (S n)) (BBook_succ_applicable (BBook_N_of_nat2 (S n)) (In_BBook_nat_coercion2 (S n)))).
apply BBook_N_cardinal_matches_coercion.
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
simpl.
rewrite Union_commutative.
rewrite identity_1.
reflexivity.
replace (Union (BBook_N_of_nat2 n) (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG (BBook_N_of_nat2 n))))) with
(app BBook_succ (BBook_N_of_nat2 n) (BBook_succ_applicable (BBook_N_of_nat2 n) (In_BBook_nat_coercion2 n))).
apply BBook_succ_in_N.
unfold BBook_succ; apply abstract_lambda.
rewrite Union_commutative; reflexivity.
apply In_BBook_nat_coercion2.
Qed.

Theorem nat_S_BBook_succ_nondependent2: forall (n: nat),
  (S n) =
  (nat_of_BBook_N ((Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG (BBook_N_of_nat2 n)))) (BBook_N_of_nat2 n)))).
Proof.
intros n.
rewrite (nat_S_BBook_succ2 n).
unfold BBook_succ; apply abstract_lambda; reflexivity.
Qed.

Theorem nat_S_BBook_succ_nondependent: forall (n: nat),
  (S n) =
  (nat_of_BBook_N ((Union (Singleton (Bchoice BIG_type inhabited_BIG (Setminus BIG (BBook_N_of_nat n)))) (BBook_N_of_nat n)))).
Proof.
intros n.
rewrite (nat_S_BBook_succ n).
unfold BBook_succ; apply abstract_lambda; reflexivity.
Qed.

Theorem BBook_N_2coercion_identity: forall (n: Ensemble BIG_type), In BBook_N n -> n = (BBook_N_of_nat (nat_of_BBook_N n)).
Proof.
intros n H.
pattern n.
apply BBook_principle_of_mathematical_induction.

rewrite <- nat_zero_BBook_zero.
apply BBook_zero_nat_zero.

intros N0 H0 H1.
unfold BBook_succ; apply abstract_lambda.
rewrite H1.
rewrite <- nat_S_BBook_succ_nondependent.
rewrite BBook_succ_nat_S_nondependent.
rewrite <- H1.
reflexivity.
rewrite <- H1; assumption.

assumption.
Qed.

Theorem nat_2coercion_identity: forall (n: nat), n = (nat_of_BBook_N (BBook_N_of_nat n)).
Proof.
intros n.
induction n.

rewrite <- BBook_zero_nat_zero.
apply nat_zero_BBook_zero.

rewrite IHn.
rewrite <- BBook_succ_nat_S_nondependent.
rewrite nat_S_BBook_succ_nondependent.
rewrite <- IHn.
reflexivity.
apply In_BBook_nat_coercion.
Qed.

(* Properties over other constructions *)

Theorem BBook_pred_partial_function: In (partial_function BBook_N1 BBook_N) BBook_pred.
Proof.
split.
split.

split.
red; intros.
induction H.
inversion H.
split.
assert (x = app BBook_succ y (BBook_succ_applicable y H0)).
apply identifying_app; assumption.
rewrite H4.
split.
apply BBook_succ_in_N.
intros H5.
assert ((app BBook_succ y (BBook_succ_applicable y H0)) = BBook_zero).
induction H5; reflexivity.
generalize H6;apply BBook_succ_is_not_BBook_zero.
assumption.

intros.
inversion H; inversion H0.
inversion H3; inversion H7.
inversion H10; inversion H13.
apply BBook_succ_injective with H4 H8.
unfold BBook_succ; do 2 (apply abstract_lambda).
rewrite <- H18; rewrite <- H22; reflexivity.
Qed.


Theorem BBook_pred_total_bijection: In (total_bijection BBook_N1 BBook_N) BBook_pred.
Proof.
split.
split.

apply BBook_pred_partial_function.

apply Extensionality_Ensembles; split.
red; intros.
induction H.
induction H.
inversion H.
inversion H2.
assert (a = app BBook_succ x (BBook_succ_applicable x H3)).
apply identifying_app; assumption.
rewrite H7.
split.
apply BBook_succ_in_N.
intros H8.
assert ((app BBook_succ x (BBook_succ_applicable x H3)) = BBook_zero).
induction H8; reflexivity.
generalize H9;apply BBook_succ_is_not_BBook_zero.

red; intros.
induction H.
assert (~(In (Singleton BBook_zero) x) -> In (domain BBook_pred) x).
pattern x.
apply BBook_principle_of_mathematical_induction.
intros.
absurd (In (Singleton BBook_zero) BBook_zero); [ assumption | intuition ].
intros.
constructor.
exists n.
constructor.
constructor.
apply app_trivial_property.
assumption.
assumption.
intuition.

split.
split.
apply BBook_pred_partial_function.
intros.
inversion H; inversion H0.
inversion H3; inversion H7.
inversion H10; inversion H13.
rewrite H18; rewrite H22; reflexivity.

split.
apply BBook_pred_partial_function.
intros.
exists (app BBook_succ y (BBook_succ_applicable y H)).
constructor.
constructor.
apply app_trivial_property.
assumption.
Qed.


(* minimum *)
(* maximum *)
(* Recursive functions *)
(* natural arithmetics *)
(* Iterate of a relation *)
(* cardinal of a finite set *)
(* transitive closure of a relation *)

