(* $Id$ *)


(** Fonctions de typage *)

val print_expr : Blast.expr -> unit

val print_substitution : Blast.substitution -> unit

val print_amn : Blast.amn -> unit


val print_type_B : Blast.type_B -> unit

(*MG
val first : 'a * 'b * 'c -> 'a
val second : 'a * 'b * 'c -> 'b
val third : 'a * 'b * 'c -> 'c
*)
val exc_expr : Blast.expr option ref
val exc_subst : Blast.substitution option ref

(*MG
val amn_cache : (string, Blast.amn) Hashtbl.t
*)
val type_in_env_dummy :
  'a ->
  (Blast.amn -> Blast.amn) *
  (Blast.expr -> Blast.id list * Blast.id list -> Blast.expr * Blast.type_B) *
  (Blast.type_B -> Blast.type_B)
val type_in_env :
  (Blast.amn -> Blast.amn) *
  (Blast.expr -> Blast.id list * Blast.id list -> Blast.expr * Blast.type_B) *
  (Blast.type_B -> Blast.type_B)
val type_amn_in_env : Blast.amn -> Blast.amn
val type_expr_in_env :
  Blast.expr -> Blast.id list * Blast.id list -> Blast.expr * Blast.type_B

(*MG
val super : Blast.type_B -> Blast.type_B

*)
val of_ast : Blast.amn -> Blast.amn
