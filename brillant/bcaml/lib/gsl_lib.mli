(* $Id$ *)

val vars :
  Variables.variable_property -> Gsl_adt.gsl -> Id_handling.Idset.t

val free_vars : Gsl_adt.gsl -> Id_handling.Idset.t

val bound_vars : Gsl_adt.gsl -> Id_handling.Idset.t

val modified_vars : Gsl_adt.gsl -> Id_handling.Idset.t

val all_vars : Gsl_adt.gsl -> Id_handling.Idset.t

val id_subst : Blast.id -> Blast.id -> Gsl_adt.gsl -> Gsl_adt.gsl
