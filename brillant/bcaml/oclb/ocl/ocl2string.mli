(*** $Id$ ***)

(** {5 Traduction de l'arbre OCL en un chaîne de caractères }
@author 
@version 
*)



(** ??? *)
val pathnamelist : Ocl.path_name_list -> string

(** écriture des constantes booléennes *)
val const : Ocl.constant -> string

(** écriture des collections *)
val collkind : Ocl.coll_kind -> string

(** écriture des opérateurs unaires (moins unaire et négation logique) *)
val unaryop : Ocl.unary_op -> string

(** écriture des opérateurs multiplicatifs (multiplication et division) *)
val multop : Ocl.multiply_op -> string

(** écriture des opérateurs additifs (addition et soustraction) *)
val addop : Ocl.add_op -> string

(** écriture des opérateurs relationnels (=, >, <, >=, <= et <>) *)
val relop : Ocl.relational_op -> string

(** écriture des opérateurs logiques (et, ou, ou exclusif, =>) *)
val logop : Ocl.logical_op -> string

(** écriture de la nature du type (type de base ou collection) *)
val typespec : Ocl.type_spec -> string

(** ??? *)
val declarator : Ocl.expr -> string

(** ??? *)
val actplist : Ocl.expr -> string

(** ??? *)
val propcallparam : Ocl.expr -> string

(** ??? *)
val formalplist : Ocl.formal_param_list -> string

(** écriture d'une expression OCL *)
val expr_str : Ocl.expr -> string

