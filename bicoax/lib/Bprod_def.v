(* Library of definitions about products *)

Require Export Bset_def.
Require Export Bset_thm.


(* TODO: move id elsewhere. The organisation of the libraries is different from the BBook, 
 which does not help in building things on top of one another *)

Inductive id (U: Type) (A: Ensemble U): Ensemble (prod U U) :=
  id_intro: forall (a: U), In U A a -> id U A (pair a a).

Theorem testing: forall (U: Type) (A B: Ensemble U), Included U A B -> Included (prod U U) (id U A) (id U B).
Proof.
unfold Included; intros.
induction H0.
constructor.
apply H; intuition.
Qed.

Definition id2 (U: Type) (A: Ensemble U): Ensemble (prod U U) :=
  Comprehension (prod U U) (fun p:(prod U U) => (
    In U A (fst p) /\ (fst p = snd p)
  )).

Theorem testing2: forall (U: Type) (A B: Ensemble U), Included U A B -> Included (prod U U) (id2 U A) (id2 U B).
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
  times_intro: forall (a: U) (b: V), In U A a -> In V B b -> times U V A B (pair a b).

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

(* prj2 *)

Definition prj2 (U V: Type) (C: Ensemble (prod U V)) (x: prod U V) : V := snd x.

(* direct product *)
(* SC: I have the feeling basic operators, even if defined upon simpler constructs,
should be defined through an Inductive declaration, it might make proofs cleaner. 
Probably at the cost of simplicity, as different inductive datatypes can not be made equal directly, one 
has to use the extensionality axiom for sets.
*)

Inductive direct_product (S U V: Type) (f: Ensemble (prod S U)) (g: Ensemble (prod S V)): Ensemble (prod S (prod U V)) :=
  direct_product_intro: forall (x: S) (y: U) (z: V), 
     In (prod S U) f (x,y) -> In (prod S V) g (x,z) -> direct_product S U V f g (x, (y, z)).

Definition direct_product2 (S U V: Type) (f: Ensemble (prod S U)) (g: Ensemble (prod S V)) :=
 fun p:(prod S (prod U V)) => In _ f (pair (fst p) (fst (snd p))) /\ In _ g (pair (fst p) (snd (snd p))).

(* parallel product *)

Inductive parallel_product (S T U V: Type) (h: Ensemble (prod S U)) (k: Ensemble (prod T V)): Ensemble (prod (prod S T) (prod U V)) :=
  parallel_product_intro: forall (x: S) (y: T) (z: U) (w: V),
    In (prod S U) h (x,z) -> In (prod T V) k (y,w) -> parallel_product S T U V h k ((x,y), (z,w)).

Definition parallel_product2 (S T U V: Type) (h: Ensemble (prod S U)) (k: Ensemble (prod T V)) :=
  fun p:(prod (prod S T) (prod U V)) => 
    In _ h ((fst (fst p)), (fst (snd p)))
  /\ In _ k ((snd (fst p)), (snd (snd p))).
