
Require Export Bdatatypes.
Require Export Binfinite_subsets.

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

(* Coercions from BBook_N to nat and conversely *)

Theorem inhabited_nat: inhabited nat.
Proof.
exact (inhabits 0%nat).
Qed.

Definition Bcardinal (S: Type) (s: Ensemble S) :=
iota _ inhabited_nat (fun n => cardinal S s n).

Definition nat_of_BBook_N (n: Ensemble BIG_type) := Bcardinal BIG_type n.

Fixpoint BBook_N_of_nat (n: nat) :=
match n with
| 0%nat => Empty_set BIG_type
| (S m) =>
   let B_m := BBook_N_of_nat m in
   Union B_m (Singleton (Bchoice _ inhabited_BIG (Setminus BIG B_m)))
end.


Theorem BBook_zero_nat_zero: BBook_zero = BBook_N_of_nat 0.
Proof.
unfold BBook_zero.
apply (empty_set_1 _ BIG).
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



(* minimum *)
(* maximum *)
(* Recursive functions *)
(* natural arithmetics *)
(* Iterate of a relation *)
(* cardinal of a finite set *)
(* transitive closure of a relation *)

