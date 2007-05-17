(* $State: Exp $ $Date$ $Revision$ *)
(*######################################################*)
(*			compile.mli			*)
(*######################################################*)

open Types
open Lambda

val compile : af2_obj -> term

val translate : af2_obj -> af2_obj -> af2_obj -> term
