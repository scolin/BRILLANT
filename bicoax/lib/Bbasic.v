
Require Export Bchapter1.
Require Export Ensembles.
Require Export Classical_sets.
Require Export Powerset_facts.
Require Export ClassicalEpsilon.

(* in: see In *)
Implicit Arguments In [U].
Notation "x ∈ y" := (In y x) (at level 11, no associativity): eB_scope.

(* notin *)

Definition NotIn (U: Type) (A:Ensemble U) (x:U) := ~ (In A x).
Implicit Arguments NotIn [U].
Notation "x ∉ y" := (NotIn y x) (at level 11, no associativity): eB_scope.


(* subseteq: see Included *)
Implicit Arguments Included [U].
Notation "x ⊆ y" := (Included x y) (at level 11, no associativity): eB_scope.

(* subset: see Strict_Included *)
Implicit Arguments Strict_Included [U].
Notation "x ⊂ y" := (Strict_Included x y) (at level 11, no associativity): eB_scope.

(* nsubseteq *)

Definition NotIncluded (U: Type) (A B:Ensemble U) := ~ (Included A B).
Implicit Arguments NotIncluded [U].
Notation "x ⊈ y" := (NotIncluded x y) (at level 11, no associativity): eB_scope.

(* nsubset *)

Definition NotStrict_Included (U: Type) (A B:Ensemble U) := ~ (Strict_Included A B).
Implicit Arguments NotStrict_Included [U].
Notation "x ⊄ y" := (NotStrict_Included x y) (at level 11, no associativity): eB_scope.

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

(* part: see Power_set *)
Implicit Arguments Power_set [U].
Notation "ℙ( x )" := (Power_set x) (at level 6, no associativity): eB_scope.

(* Example:
Theorem in_itself: In _ (Power_set nat (Full_set nat)) (Full_set nat).
Proof.
compute.
constructor.
auto with sets.
Qed.
*)

(* Axiom of choice

  It is not the axiom of choice per se, but it nonetheless allows us to define the notion of
  choice in a set.

  It is of absolute importance to note that the use of this axiom and of Classical imply
  that the option "-impredicative-set" *can not be used*: it would render coq inconsistent.
  You have been warned.
*)

(* choice is actually Hilbert's epsilon *)
Definition choice_operator := epsilon.

(* We will need this one for function application *)
Definition iota  (A:Type)(i : inhabited A)(P: A-> Prop) : A :=
  epsilon i (unique P).

(* Library of definitions about products *)

(* type for cartesian products: see prod in Init/Datatypes.v *)
(* couple: see pair in Init/Datatypes.v. This is a basic Coq construction. *)

(* A couple is noted (x,y) which is (pair x y) *)
Notation "x ↦ y" := (pair x y) (at level 71, right associativity): eB_scope.

(* first projection: see fst *)

(* second projection: see snd *)

(* cartesian product *)

Inductive times (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (prod U V) :=
  times_intro: forall (a: U) (b: V), In A a -> In B b -> times U V A B (pair a b).
Implicit Arguments times [U V].
Notation "x × y" := (times x y) (at level 61, right associativity): eB_scope.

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
