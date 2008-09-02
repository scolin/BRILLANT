(* Library of theorems about set theory *)

Require Export Bset_def.
Require Export Infinite_sets.
Require Classical.


(* subset *)

Theorem subset001: forall (U: Type) (A: Ensemble U), Included U A A.
Proof.
intros.
auto with sets.
Qed.

Theorem subset002: forall (U: Type) (A B C: Ensemble U),  (Included U A B) -> (Included U B C) -> (Included U A C).
Proof.
intros.
auto with sets.
Qed.

Theorem subset003: forall (U: Type) (A B: Ensemble U), (Included U A B) -> (Included U B A) -> A = B.
Proof.
intros.
auto with sets.
Qed.

Theorem subset004: forall (U: Type) (A B: Ensemble U) (x: U), (Included U A B) -> In U A x -> In U B x.
Proof.
intros.
auto with sets.
Qed.

(* emptyset *)

Theorem emptyset001: forall (U: Type) (x:U), ~ In U (Empty_set U) x.
Proof.
intros.
auto with sets.
Qed.

(* emptyset + subseteq *)

Theorem emptyset002: forall (U: Type) (A: Ensemble U), Included U (Empty_set U) A.
Proof.
intros.
auto with sets.
Qed.

(* comprehension schema *)

Theorem cs001: forall (U: Type) (F: U -> Prop) (x: U), (In U (Comprehension U F) x) = F x.
Proof.
intros.
auto with sets.
Qed.

Theorem cs002: forall (U: Type) (X: Prop) (A: U -> Prop), Included U (Comprehension U (fun x:U => (A x) /\ X)) A.
Proof.
intros.
unfold Included.
compute.
intuition.
Qed.

Theorem cs003: forall (U: Type) (X: Prop) (A B: U -> Prop), (Included U A B) -> Included U (Comprehension U (fun x:U => (A x) /\ X)) (Comprehension U (fun x:U => (B x) /\ X)).
Proof.
compute.
intuition.
Qed.

(* singleton *)

(* TODO: this is actually an equality *)
Theorem singleton001: forall (U: Type) (x y: U), In U (Singleton U y) x <-> (x=y).
Proof.
intros.
compute.
constructor.
intros.
elim H; reflexivity.
intros; rewrite H.
constructor.
Qed.

Theorem singleton002: forall (U: Type) (A: Ensemble U) (x: U), Included U (Singleton U x) A <-> In U A x.
Proof.
intros.
compute.
split.
intros.
apply H; intros; constructor.
intros.
elim H0; assumption.
Qed.

(* singleton + emptyset *)

Theorem singleton003: forall (U: Type) (x: U), Singleton U x <> Empty_set U.
Proof.
intros.
apply Inhabited_not_empty.
constructor 1 with x.
auto with sets.
Qed.

Theorem singleton004: forall (U: Type) (A: Ensemble U) (x: U), (A x -> Included U (Singleton U x) A).
Proof.
intros.
compute.
intros.
elim H0.
assumption.
Qed.

(* union *)

Theorem union001: forall (U: Type) (A B: Ensemble U) (x: U),  (In U (Union U A B) x) <-> (A x \/ B x). 
Proof.
compute.
split.
intros.
elim H; intuition.
intros.
elim H.
left.
intuition.
right; intuition.
Qed.

Theorem union002: forall (U: Type) (A B: Ensemble U), (Union U A B) = (Union U B A).
Proof.
intros.
auto with sets.
Qed.

Theorem union003: forall (U: Type) (A B C: Ensemble U),  (Union U A (Union U B C)) = (Union U (Union U A B) C).
Proof.
intros.
auto with sets.
Qed.

Theorem union004: forall (U: Type) (A: Ensemble U), (Union U A A) = A.
Proof.
apply Union_idempotent.
Qed.

(* union + emptyset *)

Theorem union005: forall (U: Type) (A: Ensemble U), (Union U A (Empty_set U)) = A.
Proof.
intros.
auto 6 with sets.
Qed.

Theorem union006: forall (U: Type) (A: Ensemble U), (Union U (Empty_set U) A) = A.
Proof.
intros.
auto with sets.
Qed.

(* union + subseteq *)

Theorem union007: forall (U: Type) (A B: Ensemble U), Included U A (Union U A B).
Proof.
intros.
auto with sets.
Qed.

Theorem union008: forall (U: Type) (A B: Ensemble U), Included U B (Union U A B).
Proof.
intros.
auto with sets.
Qed.

Theorem union009: forall (U: Type) (A B C: Ensemble U),  (Included U A C) -> (Included U B C) -> Included U (Union U A B) C.
Proof.
intros.
auto with sets.
Qed.

Theorem union010: forall (U: Type) (A B C: Ensemble U),  (Included U B C) -> Included U (Union U A B) (Union U A C).
Proof.
intros.
auto with sets.
Qed.

(* inter *)

Theorem inter001: forall (U: Type) (A B: Ensemble U) (x: U), (In U (Intersection U A B) x) <-> (A x /\ B x).
Proof.
intros.
compute.
split.
intros; elim H; intuition.
intros; constructor; intuition.
Qed.

Theorem inter002: forall (U: Type) (A B: Ensemble U), (Intersection U A B) = (Intersection U B A).
Proof.
apply Intersection_commutative.
Qed.

Theorem inter003: forall (U: Type) (A B C: Ensemble U),  (Intersection U A (Intersection U B C)) = (Intersection U (Intersection U A B) C).
Proof.
intros.
apply Extensionality_Ensembles.
compute.
split.
intros.
elim H; intros.
constructor.
compute.
constructor.
assumption.
elim H1; intuition.
elim H1; intuition.
intros.
elim H; intros.
constructor.
elim H0; intuition.
constructor.
elim H0; intuition.
assumption.
Qed.

Theorem inter004: forall (U: Type) (A: Ensemble U), (Intersection U A A) = A.
Proof.
intros.
auto 7 with sets.
Qed.

(* inter  + emptyset *)

Theorem inter005: forall (U: Type) (A: Ensemble U), (Intersection U A (Empty_set U)) = (Empty_set U).
Proof.
intros.
auto with sets.
Qed.

Theorem inter006: forall (U: Type) (A: Ensemble U), (Intersection U (Empty_set U) A) = (Empty_set U).
Proof.
intros.
auto with sets.
Qed.

(* inter + = *)

Theorem inter016: forall (U: Type) (A B C: Ensemble U), B = C -> ((Intersection U A B) = (Intersection U A C)).
Proof.
intros.
rewrite H; intuition.
Qed.

Theorem inter017: forall (U: Type) (A B C: Ensemble U), B = C -> ((Intersection U B A) = (Intersection U C A)).
Proof.
intros.
rewrite H; intuition.
Qed.

(* inter + singleton + emptyset *)

Theorem inter018: forall (U: Type) (A: Ensemble U) (x: U), A = (Empty_set U) -> Intersection U A (Singleton U x) = (Empty_set U).
Proof.
intros.
rewrite H.
apply Extensionality_Ensembles.
split.
unfold Included; intros.
compute in H0.
elim H0; intuition.
apply Included_Empty.
Qed.

Theorem inter019: forall (U: Type) (A: Ensemble U) (x: U), A = (Empty_set U) -> Intersection U (Singleton U x) A = (Empty_set U).
Proof.
intros.
rewrite H.
apply Extensionality_Ensembles.
split.
unfold Included; intros.
compute in H0.
elim H0; intuition.
apply Included_Empty.
Qed.

(* inter + subseteq *)

Theorem inter007: forall (U: Type) (A B: Ensemble U), Included U (Intersection U A B) A.
Proof.
intros.
auto with sets.
Qed.

Theorem inter008: forall (U: Type) (A B: Ensemble U), Included U (Intersection U A B) B.
Proof.
intros.
auto with sets.
Qed.

Theorem inter009: forall (U: Type) (A B C: Ensemble U), (Included U A C) -> Included U (Intersection U A B) C.
Proof.
unfold Included.
intros.
apply H; elim H0; intuition.
Qed.

Theorem inter010: forall (U: Type) (A B C: Ensemble U), (Included U B C) -> Included U (Intersection U A B) C.
Proof.
unfold Included.
intros.
apply H; elim H0; intuition.
Qed.

Theorem inter011: forall (U: Type) (A B C: Ensemble U), (Included U B C) -> Included U (Intersection U A B) (Intersection U A C).
Proof.
unfold Included.
intros.
split.
elim H0; intuition.
apply H; elim H0; intuition.
Qed.

(* union + inter *)

Theorem inter012: forall (U: Type) (A B: Ensemble U), (Intersection U A (Union U A B)) = A.
Proof.
intros.
apply Extensionality_Ensembles; unfold Same_set; unfold Included; split.
intros.
elim H; intuition.
intros; compute.
constructor.
assumption.
left.
assumption.
Qed.

Theorem inter013: forall (U: Type) (A B: Ensemble U), (Union U A (Intersection U A B)) = A.
Proof.
intros.
apply Extensionality_Ensembles; unfold Same_set; unfold Included; split.
intros.
elim H; intros.
assumption.
elim H0; intuition.
intros.
left; intuition.
Qed.

Theorem inter014: forall (U: Type) (A B C: Ensemble U), (Union U (Intersection U A B) (Intersection U A C)) = (Intersection U A (Union U B C)).
Proof.
intros.
apply Extensionality_Ensembles; unfold Same_set; unfold Included; split.
intros.
elim H; intros.
elim H0; intuition.
elim H0; intuition.
intros.
elim H.
intros.
induction H1.
left.
auto with sets.
right.
auto with sets.
Qed.


Theorem inter015: forall (U: Type) (A B C: Ensemble U), (Intersection U (Union U A B) (Union U A C)) = (Union U A (Intersection U B C)).
Proof.
intros.
apply Extensionality_Ensembles; unfold Same_set; unfold Included; split.
intros.
elim H; intros.
induction H0.
auto with sets.
induction H1.
auto with sets.
right.
auto with sets.
intros.
induction H.
auto with sets.
induction H.
auto with sets.
Qed.

(* minus *)

Theorem minus001: forall (U: Type) (A B: Ensemble U) (x: U), In U (Setminus U A B) x = (A x /\ ~ (B x)).
Proof.
intros.
auto with sets.
Qed.

Theorem minus002: forall (U: Type) (A B C: Ensemble U), (Setminus U A (Setminus U B C)) = (Union U (Intersection U A C) (Setminus U A B)).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included.
split.
intros.
induction H.
unfold In in H0.
unfold Setminus in H0.
cut (~ (In U B x) \/ (In U C x)).
intros.
elim H1; intros.
right; intuition.
left; intuition.
(* SC: does it really require a classical logic theorem ? *)
cut (~ In U B x \/ ~~ In U C x).
intros.
elim H1; [ left; assumption | right; apply NNPP; assumption].
apply not_and_or; assumption.
intros.
unfold In in * |- *.
unfold Setminus in * |- *.
induction H.
split.
  elim H; intuition.
compute.
cut (~ (In U B x) \/ (In U C x)).
intuition.
right; elim H; intuition.
compute.
induction H.
intuition.
Qed.

(* minus + emptyset *)

Theorem minus003: forall (U: Type) (A: Ensemble U), (Setminus U A A) = (Empty_set U).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split.
intuition.
intuition.
Qed.

Theorem minus004: forall (U: Type) (A: Ensemble U), (Setminus U A (Empty_set U)) = A.
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split; intuition.
Qed.

Theorem minus005: forall (U: Type) (A: Ensemble U), (Setminus U (Empty_set U) A) = (Empty_set U).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split; intuition.
Qed.

(* minus + subseteq *)

Theorem minus006: forall (U: Type) (A B C: Ensemble U),  (Included U B C) -> Included U (Setminus U B A) (Setminus U C A).
Proof.
unfold Included; compute.
intuition.
Qed.

Theorem minus007: forall (U: Type) (A B C: Ensemble U),  (Included U B C) -> Included U (Setminus U A C) (Setminus U A B).
Proof.
unfold Included; compute.
intuition.
Qed.

Theorem minus008: forall (U: Type) (A B C: Ensemble U),  (Included U A C) -> Included U (Setminus U A B) C.
Proof.
unfold Included; compute.
intuition.
Qed.

(* minus + union *)

Theorem minus009: forall (U: Type) (A B C: Ensemble U),  (Setminus U A (Union U B C)) = (Setminus U (Setminus U A B) C).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split.
intros.
elim H; intros.
split.
split.
assumption.
intros.
apply H1; left; assumption.
intros.
apply H1; right; assumption.
intros.
decompose [and] H.
split; [assumption | intro H4; induction H4; [apply H3; assumption | apply H1; assumption]].
Qed.

(* minus + inter *)

Theorem minus010: forall (U: Type) (A B C: Ensemble U),  (Intersection U A (Setminus U B C)) = (Setminus U (Intersection U A B) C).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; split.
intros.
induction H.
induction H0.
split.
intuition.
intuition.
intros.
induction H.
induction H.
intuition.
Qed.

Theorem minus011: forall (U: Type) (A B: Ensemble U), (Intersection U (Setminus U A B) B) = (Empty_set U).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; split.
intros.
induction H.
induction H.
intuition.
intros.
elim H.
Qed.

(* Union *)

(* TODO Theorem Union001: forall (U: Type) (A: Ensemble U) (x: U), ((Union U A) x) = (exists B:Ensemble U, B x). *)
(* Inter *)

(* TODO Theorem Inter001: forall (U: Type) (A: Ensemble U) (x: U), ((Inter A) x = /\B:A (B x)). *)
(* part *)

Theorem part001: forall (U: Type) (A X: Ensemble U), In (Ensemble U) (Power_set U A) X <-> (Included U X A).
Proof.
intros.
unfold Included.
split.
intros.
induction H.
intuition.
intros.
constructor.
intuition.
Qed.

(* part + subseteq *)

Theorem part002: forall (U: Type) (A B: Ensemble U), (Included U A B) -> Included (Ensemble U) (Power_set U A) (Power_set U B).
Proof.
unfold Included.
intros.
induction H0.
constructor.
intuition.
Qed.

(* part1 *)

Theorem part1001: forall (U: Type) (A X: Ensemble U), In (Ensemble U) (Power_set1 U A) X <-> ((In (Ensemble U) (Power_set U A) X) /\ X <> (Empty_set U)).
Proof.
intros.
unfold Power_set1.
unfold Subtract.
unfold Setminus.
split.
intros.
induction H.
split; [ assumption | ].
intro H1; apply H0; intros.
intuition.
intros.
induction H; intros.
red.
split; [ intuition | ].
compute.
intros H2; apply H0; intuition.
elim H2.
reflexivity.
Qed.


(* SC: the BPhoX (unsolved) version had Setminus _ (Power_set U A) (Empty_set (Ensemble U)).
It was wrong because of a subtlety: in the solved case it tried to remove nothing, while in the correct case below,
it removes the element that is the empty_set over elements of U. Subtle, I told you.
*)
Theorem part1002: forall (U: Type) (A: Ensemble U), (Power_set1 U A) = Setminus (Ensemble U) (Power_set U A) (Singleton (Ensemble U) (Empty_set U)).
Proof.
intuition.
Qed.

(* finite *)

(* These theorems were untyped and commented out in BPhoX. There also
seem to have been some confusion between being finite and being a set
of finite parts. To study and correct: TODO
Theorem finite001: forall (X Y: Power_finite U), In (Ensemble U) (Power_finite U) (Union (Ensemble U) X Y).

Theorem finite002: forall (X: Ensemble (Ensemble U)) (Y: Power_finite U), Included (Ensemble U) X Y -> Power_finite U X.

Theorem finite003: forall (X: Power_finite U) (Y: Ensemble U), Power_finite U (Intersection U X Y).

*)

(* finite1 *)

(* SC: Same remark as for part1002 *)
Theorem finite1001: forall (U: Type) (A: Ensemble U), (Power_finite1 U A) = Setminus (Ensemble U) (Power_finite U A) (Singleton (Ensemble U) (Empty_set U)) .
Proof.
intros.
auto with sets.
Qed.


(* 
Here follow some theorems for easier manipulation of the axiom of choice/definite description.
Most if nota all are taken from Pierre Casteran's Epsilon.v, with modifications
to accomodate for non-implicit arguments
*)


Theorem epsilon_ind :
   forall (A:Type)(i : inhabited A)(P:A->Prop)
          (Q:A->Prop), (exists x,  P x)->
                       (forall x : A, P x -> Q x) ->
                       Q (epsilon  i P).
Proof.
 intros A a  P Q exP P_Q.
 apply P_Q.
  apply epsilon_spec; assumption.
Qed.

Lemma iota_e : forall (A:Type) (i: inhabited A) (P : A -> Prop),
                     ex (unique P) ->
                     unique P (iota A i P).
Proof.
 intros A a P  H; unfold iota.
 apply epsilon_ind;auto.
Qed.

Lemma  iota_e_weak : forall (A:Type) (i: inhabited A) (P : A -> Prop),
                     ex (unique P) ->
                      P (iota A i P).
Proof.
 intros.
 case (iota_e A i P H).
 auto.
Qed.

Theorem iota_ind :
   forall (A:Type)(i: inhabited A)(P:A->Prop)
          (Q:A->Prop),
                      (forall b : A, unique P b -> Q b) ->
                       ex (unique P) ->
                       Q (iota A i P).
Proof.
  intros A a P Q H (x,H0).
 apply H.
apply iota_e.
  exists x;auto.
Qed.

Theorem iota_ind_weak :  forall (A:Type)(i: inhabited A)(P:A->Prop)
          (Q:A->Prop),
              (forall b : A,  P b -> Q b) ->
              ex (unique P) ->
              Q (iota A i P).
Proof.
 intros.
 apply H.
 apply iota_e_weak.
 auto.
Qed.


