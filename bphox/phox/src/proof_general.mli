(* $State: Exp $ $Date: 2005/02/28 14:10:08 $ $Revision: 1.4 $ *)
(*######################################################*)
(*			proof_general.mli		*)
(*######################################################*)

val is_definition : int -> string -> unit
val is_equation : int -> string -> unit
val is_hypothesis : int -> string -> unit
val is_locked : int -> unit

val menu_intro : int -> string list -> int
val menu_evaluate : int -> int
val menu_evaluate_hyp : int -> string -> int
val menu_left : string -> int -> int
val menu_elim : string -> int -> int
val menu_apply : string -> string list -> int -> int
val menu_rewrite : string list -> int -> int
val menu_rewrite_hyp : string -> string list -> int -> int
