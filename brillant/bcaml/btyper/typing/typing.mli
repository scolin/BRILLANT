(* $Id$ *)


(** Typing implementation *)


val exc_expr : Blast.expr option ref

val exc_subst : Blast.substitution option ref

val type_in_env :
  unit ->
  (Blast.amn -> Blast.amn) *
  (Blast.expr -> Blast.id list * Blast.id list -> Blast.expr * Blast.type_B) *
  (Blast.type_B -> Blast.type_B)

val type_amn_in_env : Blast.amn -> Blast.amn

val type_expr_in_env :
  Blast.expr -> Blast.id list * Blast.id list -> Blast.expr * Blast.type_B


val of_ast : Blast.amn -> Blast.amn
