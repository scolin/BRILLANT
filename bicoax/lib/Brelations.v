(* Library of definitions about set relations *)

Require Export Bderived_constructs.

(* Here we depart from Coq's definitions in Relations_1, because it is not general enough:
in Relations_1, Relation is defined upon two arguments of the same datatype, while in
general it is not the case (see {0 -> true, 1 -> false, 2 -> true} for instance. *)

(* relation *)
Definition relation (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) := 
  Power_set (times A B).
Implicit Arguments relation [U V].
Notation "x ↔ y" := (relation x y) (at level 66, right associativity): eB_scope.

(* We *must* keep the form "one argument -> Prop" because in B, Relations are sets too *)

(* domain *)

Definition domain := fun U V:Type => fun R: (Ensemble (U * V)) => fun x: U => exists y:V, R (x,y).
Implicit Arguments domain [U V].

(* range *)

Definition range := fun U V:Type => fun R: (Ensemble (U * V)) => fun y: V => exists x:U, R (x,y).
Implicit Arguments range [U V].

(* converse *)

Definition inverse := fun U V:Type => fun R: (Ensemble (U * V)) => fun (p: V * U) => In R (snd p, fst p).
Implicit Arguments inverse [U V].
Notation "x ∼" := (inverse x) (at level 16, no associativity): eB_scope.

(* composition *)
Definition composition (U V W: Type) (R: Ensemble (U * V)) (S: Ensemble (V * W)) :=
  fun (p: U * W) => exists x:V, In R (fst p,x) /\ In S (x, snd p).
Implicit Arguments composition [U V W].
Notation "x ; y" := (composition x y) (at level 51, right associativity): eB_scope.
Notation "x ∘ y" := (composition y x) (at level 61, right associativity): eB_scope.

(* identity *)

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

(* domain restriction *)

Definition domain_restriction (U V: Type) (R: Ensemble (U * V)) (s: Ensemble U) : Ensemble (U*V) :=
  fun x: U*V => In R x /\ In s (fst x).
Implicit Arguments domain_restriction [U V].

(* range restriction *)

Definition range_restriction (U V: Type) (R: Ensemble (U * V)) (t: Ensemble V) : Ensemble (U*V) :=
  fun x: U*V => In R x /\ In t (snd x).
Implicit Arguments range_restriction [U V].
Notation "x ◁ y" := (domain_restriction y x) (at level 56, right associativity): eB_scope.

(* domain subtraction *)

Definition domain_subtraction (U V: Type) (R: Ensemble (U * V)) (s: Ensemble U) : Ensemble (U*V) :=
  fun x: U*V => In R x /\ NotIn s (fst x).
Implicit Arguments domain_subtraction [U V].
Notation "x ⩤ y" := (domain_subtraction y x) (at level 56, right associativity): eB_scope.

(* range subtraction *)

Definition range_subtraction (U V: Type) (R: Ensemble (U * V)) (t: Ensemble V) : Ensemble (U*V) :=
  fun x: U*V => In R x /\ NotIn t (snd x).
Implicit Arguments range_subtraction [U V].
Notation "x ▷ y" := (range_restriction x y) (at level 46, right associativity): eB_scope.
Notation "x ⩥ y" := (range_subtraction x y) (at level 46, right associativity): eB_scope.

(* prj1 *)

Fixpoint prj1 (S T: Type) (C: (Ensemble S)*(Ensemble T)): Ensemble ((S*T)*S) :=
match C with
| (s,t) => fun triple:(S*T)*S => In (times s t) (fst triple) /\ (snd triple) = (fst (fst triple))
end.
Implicit Arguments prj1 [S T].

(* prj2 *)

Fixpoint prj2 (S T: Type) (C: (Ensemble S)*(Ensemble T)): Ensemble ((S*T)*T) :=
match C with
| (s,t) => fun triple:(S*T)*T => In (times s t) (fst triple) /\ (snd triple) = (snd (fst triple))
end.
Implicit Arguments prj2 [S T].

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
Notation "x ⊗ y" := (direct_product x y) (at level 51, right associativity): eB_scope.

Definition direct_product2 (S U V: Type) (f: Ensemble (prod S U)) (g: Ensemble (prod S V)) :=
 fun p:(prod S (prod U V)) => In f (pair (fst p) (fst (snd p))) /\ In g (pair (fst p) (snd (snd p))).
Implicit Arguments direct_product2 [S U V].

(* parallel product *)

Inductive parallel_product (S T U V: Type) (h: Ensemble (prod S U)) (k: Ensemble (prod T V)): Ensemble (prod (prod S T) (prod U V)) :=
  parallel_product_intro: forall (x: S) (y: T) (z: U) (w: V),
    In h (x,z) -> In k (y,w) -> parallel_product S T U V h k ((x,y), (z,w)).
Implicit Arguments parallel_product [S T U V].
Notation "x ∥ y" := (parallel_product x y) (at level 61, right associativity): eB_scope.


Definition parallel_product2 (S T U V: Type) (h: Ensemble (prod S U)) (k: Ensemble (prod T V)) :=
  fun p:(prod (prod S T) (prod U V)) =>
    In h ((fst (fst p)), (fst (snd p)))
  /\ In k ((snd (fst p)), (snd (snd p))).
Implicit Arguments parallel_product2 [S T U V].

(* image *)

Definition Image (U V: Type) (R: Ensemble (U * V)) (s: Ensemble U) : Ensemble V :=
  fun y: V => exists x, In s x /\ In R (x,y).
Implicit Arguments Image [U V].
Notation "x [ y ]" := (Image x y) (at level 21, right associativity): eB_scope.

(* overriding *)

Definition Override (U V: Type) (Q: Ensemble (U * V)) (P: Ensemble (U * V)) : Ensemble (U*V) :=
  fun r:U*V =>
    match r with
    | pair a b => ( In Q r /\ NotIn (domain P) a) \/ In P r
    end.
Implicit Arguments Override [U V].
Notation "x ⥷ y" := (Override x y) (at level 61, right associativity): eB_scope.


(* Library of theorems about set relations *)

(* SC: this one is interesting, as it requires an inversion step at the end *)
Theorem rel001: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (R: Ensemble (U*V)), In (relation A B) R -> In (relation B A) (inverse R).
Proof.
intros.
compute in H.
induction H.
compute in H.
compute; constructor; compute.
intros.
induction x.
generalize (H (b,a) H0).
intros.
inversion H1.
constructor; intuition.
Qed.

Theorem rel005: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (R: Ensemble (U*V)), In (relation A B) R -> Included (domain R) A.
Proof.
intros.
induction H.
compute in H |- *.
intros.
elim H0; intros.
generalize (H (x,x0) H1).
intros.
inversion H2.
intuition.
Qed.

Theorem rel006: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (R: Ensemble (U*V)), In (relation A B) R -> Included (range R) B.
Proof.
intros.
induction H.
compute in H |- *.
intros.
elim H0; intros.
generalize (H (x0,x) H1).
intros.
inversion H2.
intuition.
Qed.

(* TODO: well-foundedness. The following commented claims from bphox seem a bit rushed :-P
The well-foundedness theorems of Coq seem general enough to deal directly with it
*)

(*
claim rel00 /\R (well.founded R -> /\X (\/x X x -> \/x (X x & /\y (X y -> ~ R (y,x))))).
*)

(*
claim rel007 /\A,B,C /\R:(relation A B) /\S:(relation B C) (relation A C) (R ; S).
*)

(* lexical order is well founded

claim rel008 /\R,S (well.founded R -> well.founded S -> well.founded (lexical.order R S)).
*)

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
