(* Library of definitions about set relations *)

Require Export Bprod_thm.

(* Here we depart from Coq's definitions in Relations_1, because it is not general enough:
in Relations_1, Relation is defined upon two arguments of the same datatype, while in
general it is not the case (see {0 -> true, 1 -> false, 2 -> true} for instance. *)

Section Relations_definitions.

  Parameter U V: Type.

  (* relation *)
Definition rel := fun A: Ensemble U => fun B: Ensemble V => Power_set _ (times A B).

  (* We *must* keep the form "one argument -> Prop" because in B, Relations are sets too *)

(* domain *)

Definition domain := fun x: U => exists y:V, R (x,y).
(* range *)

Definition range := fun y: V => exists x:U, R (x,y).

(* converse *)

Definition inv := fun (p: V * U) => In _ R (snd p, fst p).

End Relations_definitions.

(* composition *)

Definition machin := fun A: Ensemble Bprod_def.U => fun B: Ensemble Bprod_def.V => Power_set _ (times A B).

Definition composition (W: Type) (R: Relation) (S: Relation V W) := 
  fun (p: U * W) => forall (x: V), In _ R (fst p,x) /\ In _ S (x, snd p).

(* def rInfix R ";" S = \c /\x,y,z (R (x,y) & S (y,z) -> c = (x,z)). *)

(* identity *)

(* def id S = \c /\x:S c = (x,x).  *)

(* domain restriction *)

(* range restriction *)

(* domain subtraction *)

(* range subtraction *)

(* image *)

(* overwriting *)

End Relations_definitions.
