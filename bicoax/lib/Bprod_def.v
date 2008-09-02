(* Library of definitions about products *)

Require Export Bset_def.

(* TODO: move id elsewhere. The organisation of the libraries is different from the BBook, 
 which does not help in building things on top of one another *)

Inductive id (U: Type) (A: Ensemble U): Ensemble (prod U U) :=
  id_intro: forall (a: U), In U A a -> id U A (pair a a).

Theorem testing: forall (U: Type) (A B: Ensemble U), Included U A B -> Included (prod U U) (id  U A) (id U B).
unfold Included; intros.
induction H0.
constructor.
apply H; intuition.
Qed.

Definition id2 (U:Type) (A: Ensemble U): Ensemble (prod U U) :=
  Comprehension (prod U U) (fun p:(prod U U) => (
    In U A (fst p) /\ (fst p = snd p)
  )).

Theorem testing2: forall (U: Type) (A B: Ensemble U), Included U A B -> Included (prod U U) (id2  U A) (id2 U B).
unfold Included; intros.
induction H0.
constructor.
apply H; intuition.
assumption.
Qed.

Section Product_definitions.

  Parameter U V: Type.

(* type for catesian products: see prod in Init/Datatypes.v *)
(* couple: see pair in Init/Datatypes.v. This is a basic Coq construction. *)

(* A couple is noted (x,y) which is (pair x y) *)

(* first projection: see fst *)

(* second projection: see snd *)

(* cartesian product *)

Inductive times (A: Ensemble U) (B: Ensemble V): Ensemble (prod U V) :=
  times_intro: forall (a: U) (b: V), In U A a -> In V B b -> times A B (pair a b).

(* 
Theorem testing: forall (A: Ensemble U) (B: Ensemble V), forall (x: prod U V), In (prod U V) (times A B) x -> In U A (fst x).
intros.
induction H.
compute.
apply H.
Qed.
*)

(* injective couple *)

Theorem prod001: forall (x a: U) (y b: V), (x,y)= (a,b) -> x=a /\ y=b.
intros.
injection H.
intuition.
Qed.




(* prj1 *)

(*TODO def Prefix [4.75] "prj1" C = \x /\c:C (x = (fst c)). *)

(* prj2 *)

(* TODO def Prefix [4.75] "prj2" C = \y /\c:C (y = (snd c)). *)

(* direct product *)

(* TODO def rInfix R "><" S = \c /\x \/y,z  (R (x,y) & S (x,z) -> c = y,z). *)

(* parallel product *)

(* TODO def Infix h "||" k =  \c /\x,a \/y,b (h (x,y) & k (a,b) -> c = y,b). *)

End Product_definitions.
