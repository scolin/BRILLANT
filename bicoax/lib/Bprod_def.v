(* Library of definitions about products *)

Require Export Bset_def.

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
