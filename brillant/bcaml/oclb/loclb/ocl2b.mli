(* $Id$ *)

(* From OCL to B abstract syntax *)

val model_classes : Uml_abs.uml_class list ref
val model_assocs : Uml_abs.association list ref
val model_sys : Uml_abs.uml_model ref
val pathnamelist_string : Ocl.path_name_list -> string
val const_string : Ocl.constant -> string
val collkind_string : Ocl.coll_kind -> string
val unaryop_string : Ocl.unary_operator -> string
val multop_string : Ocl.multiply_operator -> string
val addop_string : Ocl.add_operator -> string
val relop_string : Ocl.relational_operator -> string
val logop_string : Ocl.logical_operator -> string
val typespec_string : Ocl.type_spec -> string
val declarator_string : Ocl.expression -> string
val actplist_string : Ocl.expression -> string
val propcallparam_string : Ocl.expression -> string
val formalplist_string : Ocl.formal_param_list -> string
val expression_string : Ocl.expression -> string
val is_attribute : Ocl.expression -> bool
val mult_un_zero : Ocl.expression -> bool
val is_unary : Ocl.expression -> bool
val find_assoc_end : Ocl.expression -> Amn.expression_droite

val ocl_b : Ocl.expression -> Amn.expression_droite
val ocl_b_const : Ocl.constant -> string
val ocl_b_nlit : Ocl.path_name_list -> Amn.expression_droite
val ocl_b_decl : Ocl.expression -> Amn.predicat
val ocl_b_decl2 : Ocl.expression -> Amn.expression_droite
val map_decl_prop :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val get_id : Ocl.path_name_list -> Uml_abs.name
val ocl_b_typespec : Ocl.type_spec -> Amn.uml_type
val new_ident : Ocl.path_name_list -> string
val class_var : Ocl.path_name_list -> Uml_abs.name
val get_vars : Ocl.expression -> Amn.ident list
val ocl_b_constraint : Ocl.expression -> Amn.machine
val obj : int ref
val get_obj : unit -> unit
val init_obj : unit -> unit
val obj_n : unit -> string
val context : Uml_abs.name ref
val get_context : unit -> Uml_abs.name
val set_context : Uml_abs.name -> unit
val context_from_type : Ocl.path_name_list -> string
val map_self_context :
  Ocl.path_name_list * Ocl.expression -> Ocl.expression
val and_list :
  Amn.expression_droite list -> Amn.expression_droite
val get_subst_pred : Ocl.expression -> Amn.expression_droite
val elim_doubles : Amn.ident list -> Amn.ident list
val get_type_vars : Amn.ident list -> Amn.expression_droite
val get_subst_vars : Amn.expression_droite -> Amn.ident list
val get_res : Ocl.expression -> Amn.expression_droite
val is_res : Ocl.expression -> bool
val devars : Amn.ident list -> string list
val is_elem_of : string list * string -> bool
val map_prop : Ocl.expression * Ocl.expression -> Ocl.expression
val is_property_of : Uml_abs.uml_model * Uml_abs.name * Uml_abs.name -> bool
val get_type :
  Uml_abs.uml_model * Uml_abs.name * Uml_abs.name ->
  Amn.expression_droite list

val ocl_b_assoc : Uml_abs.association -> Amn.expression_droite

(* val assoc : Uml_abs.association -> Amn.expression_droite *)

val ocl_b_attrib :
  Uml_abs.attribute * Uml_abs.name -> Amn.expression_droite
val ocl_b_select :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val ocl_b_reject :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val ocl_b_collect1 :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val ocl_b_collect2 :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val ocl_b_iterate :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val ocl_b_forall :
  Ocl.expression * Ocl.expression -> Amn.expression_droite
val ocl_b_exists :
  Ocl.expression * Ocl.expression -> Amn.expression_droite

(* 
val ocl_b_exists :
  Ocl.expression * Ocl.expression -> B.expression_droite
  Ocl.expression * Ocl.expression -> Amn.expression_droite
*)

(* B Abstract Syntax *)
val b_var_string : Amn.uml_type -> string
val b_op_string : Amn.operateur -> string
val b_exp_gauche : Amn.expression_gauche -> string
val b_exp_string : Amn.expression_droite -> string
val b_relation_string : Amn.elem_rel -> string
val b_pred_string : Amn.predicat -> string
val b_def_string : Amn.def -> string
val b_oper_string : Amn.operation -> string
val b_const_string : Amn.machine -> string
val b_abs_conc : Amn.expression_droite -> string
val b_abs_constraint : Amn.machine -> string
