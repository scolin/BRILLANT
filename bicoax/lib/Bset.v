(* Library of definitions for set theory *)

Require Export Blogic.
Require Export Bdatatypes.
Require Export Ensembles.

(* We define the basic sets of B *)

Definition BBOOL := Full_set bool.

Definition BZ:=Full_set Z.
Definition BN:Ensemble Z:= fun x:Z => x >=0.
Definition BZ1:Ensemble Z:= fun x:Z => x <> 0.
Definition BN1:Ensemble Z:= fun x:Z => x > 0.

Definition interval (x y:Z): Ensemble Z := fun z:Z => x <= z /\ z <= y.

Definition BConcreteIntegers: Ensemble Z:=interval MININT MAXINT.
Definition BConcreteNaturals: Ensemble Z:=interval 0 MAXINT.
Definition BConcreteIntegers1: Ensemble Z:=
  fun x:Z => (interval MININT MAXINT x) /\ x <> 0.
Definition BConcreteNaturals1: Ensemble Z:=
  fun x:Z => (interval 0 MAXINT x) /\ x <> 0.

(* in: see In *)
Implicit Arguments In [U].

(* notin *)

Definition NotIn (U: Type) (A:Ensemble U) (x:U) := ~ (In A x).
Implicit Arguments NotIn [U].

(* subseteq: see Included *)
Implicit Arguments Included [U].

(* subset: see Strict_Included *)
Implicit Arguments Strict_Included [U].

(* nsubseteq *)

Definition NotIncluded (U: Type) (A B:Ensemble U) := ~ (Included A B).
Implicit Arguments NotIncluded [U].

(* nsubset *)

Definition NotStrict_Included (U: Type) (A B:Ensemble U) := ~ (Strict_Included A B).
Implicit Arguments NotStrict_Included [U].

(* emptyset: see Empty_set *)

(*
Implicit arguments can not be set for the empty set because the type inference algorithm
has no basis for finding the correct type it is based upon.

It illustrates another interesting property of the empty set has denoted in the BBook, that
the empty set must be the empty set of a type. This gives way to the following remarks:
- The proof obligation generator will require the type of each empty set to generate the
"correct" empty set here. For instance (Empty_set Z) will correspond to all numeric sets.
- This will also require tricky definitions for abstract sets, whether they are defined in extension,
such as A= {elt1, etl2} or kept abstract. See the part about those sets below.
*)

(* Set defined in comprehension *)

(* Here we see that sets here are exactly how they were defined in BPhoX: witnesses of a property. Hence a set defined in comprehension is the truth of this property wrt its argument.

Hence if in B we have: !x. x : { z | z : Z & z >= 10}, we will have in Coq:
forall x, In (fun z:Z => z >= 10)) x.
or something close.

Here is an example illustrating it:
Theorem truc: Included (fun x => x >=1) (fun x:nat => x >=0).
Proof.
unfold Included.
intros.
compute in H.
compute.
omega.
Qed.
*)

Definition Comprehension (U:Type) (P:U->Prop):=P.
Implicit Arguments Comprehension [U].

(* Another example:
Theorem test: In _ (Comprehension (fun x:Z => x=0)) 0.
Proof.
compute.
reflexivity.
Qed.
*)

Definition ExtCons (U: Type) (x: U) (tail: U -> Prop): Ensemble U := fun z:U => (z=x \/ (tail z)).
Implicit Arguments ExtCons [U].

Notation "{= x , .. , y =}" := (ExtCons x .. (ExtCons y (fun z =>False)) .. ) (at level 0, no associativity).

Theorem machin: In (Union _ {= 1 =} {= 2 =}) 1.
compute.
left.
intuition.
Qed.

(* Abstract sets: TODO *)

(* singleton: see Singleton *)
Implicit Arguments Singleton [U].

(* union: see Union *)
Implicit Arguments Union [U].

(* inter: see Intersection *)
Implicit Arguments Intersection [U].

(* minus: see Setminus *)
Implicit Arguments Setminus [U].

(* Union: TODO *)

(* Inter: TODO *)


Require Export Powerset.
(* part: see Power_set *)
Implicit Arguments Power_set [U].

(* Example:
Theorem in_itself: In _ (Power_set nat (Full_set nat)) (Full_set nat).
Proof.
compute.
constructor.
auto with sets.
Qed.
*)

(* part1 *)

Definition Power_set1 (U:Type) (A:Ensemble U) := Subtract (Ensemble U) (Power_set A) (Empty_set U).
Implicit Arguments Power_set1 [U].

(* Example time:
Theorem easy: forall (U:Type) (A: Ensemble U), Included (Power_set1 A) (Power_set A).
Proof.
intros.
unfold Included.
unfold Power_set1.
unfold Subtract.
compute.
intuition.
Qed.
*)

Require Export Infinite_sets.
(* finite *)

Definition Power_finite (U:Type) (A: Ensemble U) := Approximant U A.
Implicit Arguments Power_finite [U].

(* Example time, again:
Theorem easyagain: forall (U: Type) (A: Ensemble U), Included (Power_finite A) (Power_set A).
Proof.
intros.
unfold Included.
unfold Power_finite.
compute.
intros.
elim H; intros.
constructor.
tauto.
Qed.
*)

(* finite1 *)

Definition Power_finite1 (U:Type) (A: Ensemble U) := Subtract (Ensemble U) (Power_finite A) (Empty_set U).
Implicit Arguments Power_finite1 [U].

(* Axiom of choice

  It is not the axiom of choice per se, but it nonetheless allows us to define the notion of
  choice in a set.

  It is of absolute importance to note that the use of this axiom and of Classical imply
  that the option "-impredicative-set" *can not be used*: it would render coq inconsistent.
  You have been warned.
*)

Require Export ClassicalEpsilon.

(* choice is actually Hilbert's epsilon *)
Definition choice_operator := epsilon.

(* We will need this one for function application *)
Definition iota  (A:Type)(i : inhabited A)(P: A-> Prop) : A :=
  epsilon i (unique P).

(* Library of definitions about products *)


(* TODO: move id elsewhere. The organisation of the libraries is different from the BBook,
 which does not help in building things on top of one another *)

Inductive id (U: Type) (A: Ensemble U): Ensemble (prod U U) :=
  id_intro: forall (a: U), In A a -> id U A (pair a a).
Implicit Arguments id [U].

Theorem testing: forall (U: Type) (A B: Ensemble U), Included A B -> Included (id A) (id B).
Proof.
unfold Included; intros.
induction H0.
constructor.
apply H; intuition.
Qed.

Definition id2 (U: Type) (A: Ensemble U): Ensemble (prod U U) :=
  Comprehension (fun p:(prod U U) => (
    In A (fst p) /\ (fst p = snd p)
  )).
Implicit Arguments id2 [U].

Theorem testing2: forall (U: Type) (A B: Ensemble U), Included A B -> Included (id2 A) (id2 B).
Proof.
unfold Included; intros.
induction H0.
constructor.
apply H; intuition.
assumption.
Qed.

(* type for cartesian products: see prod in Init/Datatypes.v *)
(* couple: see pair in Init/Datatypes.v. This is a basic Coq construction. *)

(* A couple is noted (x,y) which is (pair x y) *)

(* first projection: see fst *)

(* second projection: see snd *)

(* cartesian product *)

Inductive times (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (prod U V) :=
  times_intro: forall (a: U) (b: V), In A a -> In B b -> times U V A B (pair a b).
Implicit Arguments times [U V].

(*
Theorem testing: forall (U V: Type) (A: Ensemble U) (B: Ensemble V), forall (x: prod U V), In (prod U V) (times A B) x -> In U A (fst x).
Proof.
intros.
induction H.
compute.
apply H.
Qed.
*)

(* injective couple *)

Theorem prod001: forall (U V: Type) (x a: U) (y b: V), (x,y)= (a,b) -> x=a /\ y=b.
Proof.
intros.
injection H.
intuition.
Qed.

(* prj1 *)

Definition prj1 (U V: Type) (C: Ensemble (prod U V)) (x: prod U V) : U := fst x.
Implicit Arguments prj1 [U V].

(* prj2 *)

Definition prj2 (U V: Type) (C: Ensemble (prod U V)) (x: prod U V) : V := snd x.
Implicit Arguments prj2 [U V].

(* direct product *)
(* SC: I have the feeling basic operators, even if defined upon simpler constructs,
should be defined through an Inductive declaration, it might make proofs cleaner.
Probably at the cost of simplicity, as different inductive datatypes can not be made equal directly, one
has to use the extensionality axiom for sets.
*)

Inductive direct_product (S U V: Type) (f: Ensemble (prod S U)) (g: Ensemble (prod S V)): Ensemble (prod S (prod U V)) :=
  direct_product_intro: forall (x: S) (y: U) (z: V),
     In f (x,y) -> In g (x,z) -> direct_product S U V f g (x, (y, z)).
Implicit Arguments direct_product [S U V].

Definition direct_product2 (S U V: Type) (f: Ensemble (prod S U)) (g: Ensemble (prod S V)) :=
 fun p:(prod S (prod U V)) => In f (pair (fst p) (fst (snd p))) /\ In g (pair (fst p) (snd (snd p))).
Implicit Arguments direct_product2 [S U V].

(* parallel product *)

Inductive parallel_product (S T U V: Type) (h: Ensemble (prod S U)) (k: Ensemble (prod T V)): Ensemble (prod (prod S T) (prod U V)) :=
  parallel_product_intro: forall (x: S) (y: T) (z: U) (w: V),
    In h (x,z) -> In k (y,w) -> parallel_product S T U V h k ((x,y), (z,w)).
Implicit Arguments parallel_product [S T U V].


Definition parallel_product2 (S T U V: Type) (h: Ensemble (prod S U)) (k: Ensemble (prod T V)) :=
  fun p:(prod (prod S T) (prod U V)) =>
    In h ((fst (fst p)), (fst (snd p)))
  /\ In k ((snd (fst p)), (snd (snd p))).
Implicit Arguments parallel_product2 [S T U V].


(* Library of theorems about set theory *)


(* subset *)

Theorem subset001: forall (U: Type) (A: Ensemble U), Included A A.
Proof.
intros.
auto with sets.
Qed.

Theorem subset002: forall (U: Type) (A B C: Ensemble U),  (Included A B) -> (Included B C) -> (Included A C).
Proof.
intros.
auto with sets.
Qed.

Theorem subset003: forall (U: Type) (A B: Ensemble U), (Included A B) -> (Included B A) -> A = B.
Proof.
intros.
auto with sets.
Qed.

Theorem subset004: forall (U: Type) (A B: Ensemble U) (x: U), (Included A B) -> In A x -> In B x.
Proof.
intros.
auto with sets.
Qed.

(* emptyset *)

Theorem emptyset001: forall (U: Type) (x:U), ~ In (Empty_set U) x.
Proof.
intros.
auto with sets.
Qed.

(* emptyset + subseteq *)

Theorem emptyset002: forall (U: Type) (A: Ensemble U), Included (Empty_set U) A.
Proof.
intros.
auto with sets.
Qed.

(* comprehension schema *)

Theorem cs001: forall (U: Type) (F: U -> Prop) (x: U), (In (Comprehension F) x) = F x.
Proof.
intros.
auto with sets.
Qed.

Theorem cs002: forall (U: Type) (X: Prop) (A: U -> Prop), Included (Comprehension (fun x:U => (A x) /\ X)) A.
Proof.
intros.
unfold Included.
compute.
intuition.
Qed.

Theorem cs003: forall (U: Type) (X: Prop) (A B: U -> Prop), (Included A B) -> Included (Comprehension (fun x:U => (A x) /\ X)) (Comprehension (fun x:U => (B x) /\ X)).
Proof.
compute.
intuition.
Qed.

(* singleton *)

(* TODO: this is actually an equality *)
Theorem singleton001: forall (U: Type) (x y: U), In (Singleton y) x <-> (x=y).
Proof.
intros.
compute.
constructor.
intros.
elim H; reflexivity.
intros; rewrite H.
constructor.
Qed.

Theorem singleton002: forall (U: Type) (A: Ensemble U) (x: U), Included (Singleton x) A <-> In A x.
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

Theorem singleton003: forall (U: Type) (x: U), Singleton x <> Empty_set U.
Proof.
intros.
apply Inhabited_not_empty.
constructor 1 with x.
auto with sets.
Qed.

Theorem singleton004: forall (U: Type) (A: Ensemble U) (x: U), (A x -> Included (Singleton x) A).
Proof.
intros.
compute.
intros.
elim H0.
assumption.
Qed.

(* union *)

Theorem union001: forall (U: Type) (A B: Ensemble U) (x: U),  (In (Union A B) x) <-> (A x \/ B x).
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

Theorem union002: forall (U: Type) (A B: Ensemble U), (Union A B) = (Union B A).
Proof.
intros.
auto with sets.
Qed.

Theorem union003: forall (U: Type) (A B C: Ensemble U),  (Union A (Union B C)) = (Union (Union A B) C).
Proof.
intros.
auto with sets.
Qed.

Theorem union004: forall (U: Type) (A: Ensemble U), (Union A A) = A.
Proof.
apply Union_idempotent.
Qed.

(* union + emptyset *)

Theorem union005: forall (U: Type) (A: Ensemble U), (Union A (Empty_set U)) = A.
Proof.
intros.
auto 6 with sets.
Qed.

Theorem union006: forall (U: Type) (A: Ensemble U), (Union (Empty_set U) A) = A.
Proof.
intros.
auto with sets.
Qed.

(* union + subseteq *)

Theorem union007: forall (U: Type) (A B: Ensemble U), Included A (Union A B).
Proof.
intros.
auto with sets.
Qed.

Theorem union008: forall (U: Type) (A B: Ensemble U), Included B (Union A B).
Proof.
intros.
auto with sets.
Qed.

Theorem union009: forall (U: Type) (A B C: Ensemble U),  (Included A C) -> (Included B C) -> Included (Union A B) C.
Proof.
intros.
auto with sets.
Qed.

Theorem union010: forall (U: Type) (A B C: Ensemble U),  (Included B C) -> Included (Union A B) (Union A C).
Proof.
intros.
auto with sets.
Qed.

(* inter *)

Theorem inter001: forall (U: Type) (A B: Ensemble U) (x: U), (In (Intersection A B) x) <-> (A x /\ B x).
Proof.
intros.
compute.
split.
intros; elim H; intuition.
intros; constructor; intuition.
Qed.

Theorem inter002: forall (U: Type) (A B: Ensemble U), (Intersection A B) = (Intersection B A).
Proof.
apply Intersection_commutative.
Qed.

Theorem inter003: forall (U: Type) (A B C: Ensemble U),  (Intersection A (Intersection B C)) = (Intersection (Intersection A B) C).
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

Theorem inter004: forall (U: Type) (A: Ensemble U), (Intersection A A) = A.
Proof.
intros.
auto 7 with sets.
Qed.

(* inter  + emptyset *)

Theorem inter005: forall (U: Type) (A: Ensemble U), (Intersection A (Empty_set U)) = (Empty_set U).
Proof.
intros.
auto with sets.
Qed.

Theorem inter006: forall (U: Type) (A: Ensemble U), (Intersection (Empty_set U) A) = (Empty_set U).
Proof.
intros.
auto with sets.
Qed.

(* inter + = *)

Theorem inter016: forall (U: Type) (A B C: Ensemble U), B = C -> ((Intersection A B) = (Intersection A C)).
Proof.
intros.
rewrite H; intuition.
Qed.

Theorem inter017: forall (U: Type) (A B C: Ensemble U), B = C -> ((Intersection B A) = (Intersection C A)).
Proof.
intros.
rewrite H; intuition.
Qed.

(* inter + singleton + emptyset *)

Theorem inter018: forall (U: Type) (A: Ensemble U) (x: U), A = (Empty_set U) -> Intersection A (Singleton x) = (Empty_set U).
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

Theorem inter019: forall (U: Type) (A: Ensemble U) (x: U), A = (Empty_set U) -> Intersection (Singleton x) A = (Empty_set U).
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

Theorem inter007: forall (U: Type) (A B: Ensemble U), Included (Intersection A B) A.
Proof.
intros.
auto with sets.
Qed.

Theorem inter008: forall (U: Type) (A B: Ensemble U), Included (Intersection A B) B.
Proof.
intros.
auto with sets.
Qed.

Theorem inter009: forall (U: Type) (A B C: Ensemble U), (Included A C) -> Included (Intersection A B) C.
Proof.
unfold Included.
intros.
apply H; elim H0; intuition.
Qed.

Theorem inter010: forall (U: Type) (A B C: Ensemble U), (Included B C) -> Included (Intersection A B) C.
Proof.
unfold Included.
intros.
apply H; elim H0; intuition.
Qed.

Theorem inter011: forall (U: Type) (A B C: Ensemble U), (Included B C) -> Included (Intersection A B) (Intersection A C).
Proof.
unfold Included.
intros.
split.
elim H0; intuition.
apply H; elim H0; intuition.
Qed.

(* union + inter *)

Theorem inter012: forall (U: Type) (A B: Ensemble U), (Intersection A (Union A B)) = A.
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

Theorem inter013: forall (U: Type) (A B: Ensemble U), (Union A (Intersection A B)) = A.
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

Theorem inter014: forall (U: Type) (A B C: Ensemble U), (Union (Intersection A B) (Intersection A C)) = (Intersection A (Union B C)).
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


Theorem inter015: forall (U: Type) (A B C: Ensemble U), (Intersection (Union A B) (Union A C)) = (Union A (Intersection B C)).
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

Theorem minus001: forall (U: Type) (A B: Ensemble U) (x: U), In (Setminus A B) x = (A x /\ ~ (B x)).
Proof.
intros.
auto with sets.
Qed.

Theorem minus002: forall (U: Type) (A B C: Ensemble U), (Setminus A (Setminus B C)) = (Union (Intersection A C) (Setminus A B)).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included.
split.
intros.
induction H.
unfold In in H0.
unfold Setminus in H0.
cut (~ (In B x) \/ (In C x)).
intros.
elim H1; intros.
right; intuition.
left; intuition.
(* SC: does it really require a classical logic theorem ? *)
cut (~ In B x \/ ~~ In C x).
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
cut (~ (In B x) \/ (In C x)).
intuition.
right; elim H; intuition.
compute.
induction H.
intuition.
Qed.

(* minus + emptyset *)

Theorem minus003: forall (U: Type) (A: Ensemble U), (Setminus A A) = (Empty_set U).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split.
intuition.
intuition.
Qed.

Theorem minus004: forall (U: Type) (A: Ensemble U), (Setminus A (Empty_set U)) = A.
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split; intuition.
Qed.

Theorem minus005: forall (U: Type) (A: Ensemble U), (Setminus (Empty_set U) A) = (Empty_set U).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included; compute; split; intuition.
Qed.

(* minus + subseteq *)

Theorem minus006: forall (U: Type) (A B C: Ensemble U),  (Included B C) -> Included (Setminus B A) (Setminus C A).
Proof.
unfold Included; compute.
intuition.
Qed.

Theorem minus007: forall (U: Type) (A B C: Ensemble U),  (Included B C) -> Included (Setminus A C) (Setminus A B).
Proof.
unfold Included; compute.
intuition.
Qed.

Theorem minus008: forall (U: Type) (A B C: Ensemble U),  (Included A C) -> Included (Setminus A B) C.
Proof.
unfold Included; compute.
intuition.
Qed.

(* minus + union *)

Theorem minus009: forall (U: Type) (A B C: Ensemble U),  (Setminus A (Union B C)) = (Setminus (Setminus A B) C).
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

Theorem minus010: forall (U: Type) (A B C: Ensemble U),  (Intersection A (Setminus B C)) = (Setminus (Intersection A B) C).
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

Theorem minus011: forall (U: Type) (A B: Ensemble U), (Intersection (Setminus A B) B) = (Empty_set U).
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

(* TODO Theorem Union001: forall (U: Type) (A: Ensemble U) (x: U), ((Union A) x) = (exists B:Ensemble U, B x). *)
(* Inter *)

(* TODO Theorem Inter001: forall (U: Type) (A: Ensemble U) (x: U), ((Inter A) x = /\B:A (B x)). *)
(* part *)

Theorem part001: forall (U: Type) (A X: Ensemble U), In (Power_set A) X <-> (Included X A).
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

Theorem part002: forall (U: Type) (A B: Ensemble U), (Included A B) -> Included (Power_set A) (Power_set B).
Proof.
unfold Included.
intros.
induction H0.
constructor.
intuition.
Qed.

(* part1 *)

Theorem part1001: forall (U: Type) (A X: Ensemble U), In (Power_set1 A) X <-> ((In (Power_set A) X) /\ X <> (Empty_set U)).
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


(* SC: the BPhoX (unsolved) version had Setminus (Power_set A) (Empty_set (Ensemble U)).
It was wrong because of a subtlety: in the solved case it tried to remove nothing, while in the correct case below,
it removes the element that is the empty_set over elements of U. Subtle, I told you.
*)
Theorem part1002: forall (U: Type) (A: Ensemble U), (Power_set1 A) = Setminus (Power_set A) (Singleton (Empty_set U)).
Proof.
intuition.
Qed.

(* finite *)

(* These theorems were untyped and commented out in BPhoX. There also
seem to have been some confusion between being finite and being a set
of finite parts. To study and correct: TODO
Theorem finite001: forall (X Y: Power_finite U), In (Ensemble U) (Power_finite U) (Union X Y).

Theorem finite002: forall (X: Ensemble (Ensemble U)) (Y: Power_finite U), Included X Y -> Power_finite U X.

Theorem finite003: forall (X: Power_finite U) (Y: Ensemble U), Power_finite (Intersection X Y).

*)

(* finite1 *)

(* SC: Same remark as for part1002 *)
Theorem finite1001: forall (U: Type) (A: Ensemble U), (Power_finite1 A) = Setminus (Power_finite A) (Singleton (Empty_set U)) .
Proof.
intros.
auto with sets.
Qed.


(*
Here follow some theorems for easier manipulation of the axiom of choice/definite description.
Most if not all are taken from Pierre Casteran's Epsilon.v, with modifications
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


(* Library of theorems about products *)


Theorem prod002: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (x: U) (y: V),  In A x -> In B y -> In (times A B) (x,y).
Proof.
intros.
constructor; assumption.
Qed.

Theorem prod003: forall (U V: Type) (X: Prop) (A: Ensemble U) (B: Ensemble V) (z: prod U V),
  (forall (x: U) (y: V), In A x -> In B y -> z = (x,y) -> X) -> In (times A B) z -> X.
Proof.
intros.
induction H0.
apply H with a b; intuition.
Qed.

Theorem prod004: forall (U V: Type) (X: Prop) (x x': U) (y y': V), ((x = x' -> y = y' -> X) -> (x,y) = (x',y') -> X).
Proof.
intros.
apply H; injection H0; intuition.
Qed.

Theorem prod005: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In (times A B) z -> (exists x:U, fst z = x).
Proof.
intros.
induction H.
exists a; intuition.
Qed.

Theorem prod006: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In (times A B) z -> (exists y: V, snd z = y).
Proof.
intros.
induction H.
exists b; intuition.
Qed.

Theorem prod007: forall (U V: Type) (x: U) (y: V), fst (x,y) = x.
Proof.
intuition.
Qed.

Theorem prod008: forall (U V: Type) (x: U) (y: V), snd (x,y) = y.
Proof.
intuition.
Qed.

Theorem prod009: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In (times A B) z -> In A (fst z).
Proof.
intros.
induction H.
intuition.
Qed.

(* SC: An alternative to show that bicoax definitions of sets are really close to that of bphox *)
Theorem prod009_2: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In (times A B) z -> A (fst z).
Proof.
intros.
induction H.
intuition.
Qed.

Theorem prod010: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In (times A B) z -> In B (snd z).
Proof.
intros.
induction H.
intuition.
Qed.

Theorem prod011: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (x: U * V), In (times A B) x -> (fst x, snd x)=x.
Proof.
intros.
induction H.
intuition.
Qed.

(* times + subseteq *)

Theorem times002: forall (U V: Type) (A C: Ensemble U) (B D: Ensemble V), Included A C -> Included B D -> Included (times A B) (times C D).
Proof.
unfold Included.
intros.
induction H1.
constructor; intuition.
Qed.

(* prj1 *)

(* untested
SC: not the correct type, thus should'nt work
theorem prj1001 /\A,B (prj1 A times B = A).
*)

(* prj2 *)

(* untested
SC: see remark for prj1001
theorem prj2001 /\A,B (prj2 A times B = B).
*)
