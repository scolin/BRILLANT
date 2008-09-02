(* Library of definitions about set relations *)

Require Export Bprod_thm.

(* Here we depart from Coq's definitions in Relations_1, because it is not general enough:
in Relations_1, Relation is defined upon two arguments of the same datatype, while in
general it is not the case (see {0 -> true, 1 -> false, 2 -> true} for instance. *)

  (* relation *)
Definition rel := fun U V:Type => fun A: Ensemble U => fun B: Ensemble V => Power_set _ (times U V A B).

  (* We *must* keep the form "one argument -> Prop" because in B, Relations are sets too *)

(* domain *)

Definition domain := fun U V:Type => fun R: (Ensemble (U * V)) => fun x: U => exists y:V, R (x,y).

(* range *)

Definition range := fun U V:Type => fun R: (Ensemble (U * V)) => fun y: V => exists x:U, R (x,y).

(* converse *)

Definition inv := fun U V:Type => fun R: (Ensemble (U * V)) => fun (p: V * U) => In _ R (snd p, fst p).

(* composition *)
Definition composition (U V W: Type) (R: Ensemble (U * V)) (S: Ensemble (V * W)) := 
  fun (p: U * W) => forall (x: V), In _ R (fst p,x) /\ In _ S (x, snd p).

(* identity: see Bprod_def *)

(* domain restriction: TODO *)

(* range restriction: TODO *)

(* domain subtraction: TODO *)

(* range subtraction: TODO *)

(* image: TODO *)

(* overwriting: TODO *)
