(* $Id$ *)

(** Generalized Substitution Language (See BBook p. ???)*)

(** From AMN Substitution to GSL substitution *)

val subst_to_gsl : Id_handling.Idset.t -> Blast.substitution -> Gsl_adt.gsl

(** Applying a GSL substitution to a predicate *)
 
val gsl_apply : Gsl_adt.gsl -> Blast.predicate -> Blast.predicate

(** ?? *)

val calculate : Blast.predicate -> Blast.predicate
