(**Here is the  Generalized Substitution Language  Abstract Data Type
@author Samuel Colin*)

type gsl =
    Gsl_affect of (Blast.id * Blast.expr) list
  | Gsl_skip
  | Gsl_precondition of Blast.predicate * gsl
  | Gsl_bChoice of gsl * gsl
  | Gsl_guard of Blast.predicate * gsl
  | Gsl_uChoice of Blast.id list * gsl
  | Gsl_parallel of gsl * gsl
  | Gsl_sequence of gsl * gsl
  | Gsl_while of Blast.predicate * gsl * Blast.expr * Blast.predicate
