(* $Id$ *)

open Blast

(*
\subsection{Substitutions généralisées : type abstrait}
*)

(** Generalized Substituion Language  Abstract Data Type*)

type gsl=
  | Gsl_affect of (id * expr) list (** Affectation *)
  | Gsl_skip (** Skip *)
  | Gsl_precondition of predicate * gsl (** PreCondition *)
  | Gsl_bChoice of gsl * gsl (** Choice *)
  | Gsl_guard of predicate * gsl (** Guard *)
  | Gsl_uChoice of ids * gsl (** Unbounded Choice *)
  | Gsl_parallel of gsl * gsl (** Parallel substitution *)
  | Gsl_sequence of gsl * gsl (** Sequence substitution *)
  | Gsl_while of predicate * gsl * expr * predicate (** While Loop Substitution *)

