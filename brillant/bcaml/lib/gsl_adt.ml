(* $Id$ *)

open Blast

(*
\subsection{Substitutions généralisées : type abstrait}
*)

type gsl=
  | Gsl_affect of (id * expr) list
  | Gsl_skip
  | Gsl_precondition of predicate * gsl
  | Gsl_bChoice of gsl * gsl
  | Gsl_guard of predicate * gsl
  | Gsl_uChoice of ids * gsl
  | Gsl_parallel of gsl * gsl
  | Gsl_sequence of gsl * gsl
  | Gsl_while of predicate * gsl * expr * predicate

