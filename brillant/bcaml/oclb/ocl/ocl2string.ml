(*** $Id$ ***)





(** {5 Traduction de l'arbre OCL en un chaîne de caractères }
@author 
@version 
@see 
*)



open Ocl





(** ??? *)
let rec pathnamelist_string u =
  match u with
      Ocl.Name_lit v -> "Name_lit("^v^")"
    | Number_lit v -> "Number_lit("^v^")"
    | Type_lit v -> "Type_lit("^v^")"
    | String_lit v -> "String_lit("^v^")"
    | Const v -> "Constant("^(const_string v)^")"
    | Tlist (v,w) -> "Tlist("^(pathnamelist_string v)^(pathnamelist_string w)^")"
    | Path (v,w) -> "Path("^(pathnamelist_string v)^(pathnamelist_string w)^")"
    | Nlist (v,w) -> "Nlist("^(pathnamelist_string v)^(pathnamelist_string w)^")"

(** écriture des constantes booléennes *)
and const_string u =
  match u with
      True -> "True"
    | False -> "False"

(** écriture des collections *)
and collkind_string u =
  match u with
      Set -> "Set"
    | Bag -> "Bag"
    | Ocl.Sequence -> "Sequence"
    | Collection -> "Collection"

(** écriture des opérateurs unaires (moins unaire et négation logique) *)	
and unaryop_string u =
  match u with
      Minus_op -> "Minus"
    | Not -> "Not"

(** écriture des opérateurs multiplicatifs (multiplication et division) *)
and multop_string u =
  match u with
      Multiply -> "Mult"
    | Divide -> "Div"

(** écriture des opérateurs additifs (addition et soustraction) *)
and addop_string u =
  match u with
      Ocl.Plus -> "Plus"
    | Ocl.Minus -> "Minus"

(** écriture des opérateurs relationnels (=, >, <, >=, <= et <>) *)
and relop_string u =
  match u with
      Ocl.Equal -> "Equal"
    | Ocl.Sup -> "Sup"
    | Ocl.Low -> "Low"
    | Ocl.Supequal -> "Supeq"
    | Ocl.Lowequal -> "Loweq"
    | Ocl.Different -> "Diff"

(** écriture des opérateurs logiques (et, ou, ou exclusif, =>) *)
and logop_string u =
  match u with
      Ocl.And -> "And"
    | Ocl.Or -> "Or"
    | Ocl.Xor -> "Xor"
    | Ocl.Implies -> "Implies"

(** écriture de la nature du type (type de base ou collection) *)
and typespec_string u =
  match u with
      Simp_type v -> "Simp_type("^pathnamelist_string v^")"
    | Coll_type (v,w) -> "Coll_type("^collkind_string v^pathnamelist_string w^")"	
	
(** ??? *)
and declarator_string u =
  match u with
      Decl1 (v,w) ->
	"Decl1("^(pathnamelist_string v)^(typespec_string w)^")"
    | Decl3 (v,w,x,y) ->
	"Decl3("^(pathnamelist_string v)^(pathnamelist_string w)
	^(typespec_string x)^(expr_string y)^")"
    | Decl4 (v,w,x,y,z) ->
	"Decl4("^(pathnamelist_string v)^(typespec_string w)
	^(pathnamelist_string x)^(typespec_string y)^(expr_string z)^")"
    | _ -> failwith "declarator_string()"

(** ??? *)
and actplist_string u =
  match u with
      Act_p_list v -> "Act_p_list("^(expr_string v)^")"
    | Act_p_list1 (v,w) -> "Act_p_list1("^(expr_string v)^(expr_string w)^")"
    | _ -> failwith "actplist_string()"

(** ??? *)
and propcallparam_string u =
  match u with
      Prop_call_par1 -> "Prop_call_par1"
    | Prop_call_par2 v -> "Prop_call_par2("^(expr_string v)^")"
    | Prop_call_par3 (v,w) -> "Prop_call_par3("^(expr_string v)^(typespec_string w)^")"
    | Prop_call_par4 (v,w) -> "Prop_call_par4("^(expr_string v)^(expr_string w)^")"
    | _ -> failwith "propcallparam_string()"

(** ??? *)
and formalplist_string u =
  match u with
      Formal_par1 (v,w) -> "Formal_par1("^v^(typespec_string w)^")"
    | Formal_par2 (v,w,x) -> "Formal_par2("^v^(typespec_string w)^(formalplist_string x)^")"

(** écriture d'une expression OCL *)
and expr_string u =
  match u with
      Prim_exp v -> "Prim_exp("^(pathnamelist_string v)^")"
    | Decl1 (v,w) ->
	"Decl1("^(pathnamelist_string v)^(typespec_string w)^")"
    | Decl3 (v,w,x,y) ->
	"Decl3("^(pathnamelist_string v)^(pathnamelist_string w)
	^(typespec_string x)^(expr_string y)^")"
    | Decl4 (v,w,x,y,z) ->
	"Decl4("^(pathnamelist_string v)^(typespec_string w)
	^(pathnamelist_string x)^(typespec_string y)^(expr_string z)^")"

    | Act_p_list v -> "Act_p_list("^(expr_string v)^")"
    | Act_p_list1 (v,w) -> "Act_p_list1("^(expr_string v)^(expr_string w)^")"

    | Qualif v -> "Qualifiers("^(expr_string v)^")"

    | Prop_call_par1 -> "Prop_call_par1"
    | Prop_call_par2 v -> "Prop_call_par2("^(expr_string v)^")"
    | Prop_call_par3 (v,w) -> "Prop_call_par3("^(expr_string v)
                              ^(typespec_string w)^")"
    | Prop_call_par4 (v,w) -> "Prop_call_par4("^(expr_string v)
                              ^(expr_string w)^")"

    | Forall v -> "Forall("^(propcallparam_string v)^")"
    | Exists v -> "Exist("^(propcallparam_string v)^")"
    | Iterate v -> "Iterate("^(propcallparam_string v)^")"
    | Reject v -> "Reject("^(propcallparam_string v)^")"
    | Collect v -> "Collect("^(propcallparam_string v)^")"
    | Select v -> "Select("^(propcallparam_string v)^")"

    | Prop_call1 v -> "Prop_call1(" (* ??? ^(pathnamelist_string v)^")" ??? *)
    | Prop_call2 v -> "Prop_call2("^(pathnamelist_string v)^")"
    | Prop_call3 (v,w) -> "Prop_call3("^(pathnamelist_string v)^(expr_string w)^")"
    | Prop_call4 (v,w) -> "Prop_call4("^(pathnamelist_string v)^(expr_string w)^")"
    | Prop_call5 (v,w) -> "Prop_call5("^(pathnamelist_string v)^(expr_string w)^")"
    | Prop_call6 (v,w) -> "Prop_call6("^(pathnamelist_string v)^(expr_string w)^")"
    | Prop_call7 (v,w,x) -> "Prop_call7("^(pathnamelist_string v)
                            ^(expr_string w)^(expr_string x)^")"
    | Prop_call8 (v,w,x) -> "Prop_call8("^(pathnamelist_string v)
                            ^(expr_string w)^(expr_string x)^")"

    | Coll_item2 (v,w) -> "Coll_item2("^(expr_string v)^(expr_string w)^")"
    | Lit_coll1 v -> "Lit_coll1("^(collkind_string v)^")"
    | Lit_coll2 (v,w) -> "Lit_coll2("^(collkind_string v)^(expr_string w)^")"

    | Postf_exp3 (v,w) -> "Postf_exp3("^(expr_string v)^(expr_string w)^")"
    | Postf_exp4 (v,w) -> "Postf_exp4("^(expr_string v)^(expr_string w)^")"

    | Unary_exp1 (v,w) -> "Unary_exp1("^(unaryop_string v)^(expr_string w)^")"
    | Mult_exp2 (v,w,x) -> "Mult_exp2("^(multop_string v)^(expr_string w)^(expr_string x)^")"
    | Add_exp2 (v,w,x) -> "Add_exp2("^(addop_string v)^(expr_string w)^(expr_string x)^")"    
    | Rel_exp2 (v,w,x) -> "Rel_exp2("^(relop_string v)^(expr_string w)^(expr_string x)^")"
    | Log_exp2 (v,w,x) -> "Log_exp2("^(logop_string v)^(expr_string w)^(expr_string x)^")"

    | If_exp (v,w,x) -> "If_exp("^(expr_string v)^(expr_string w)^(expr_string x)^")"

    | Context1 v -> "Context1("^(expr_string v)^")"    
    | Context2 v -> "Context2("^(typespec_string v)^")"
    | Pre1 (v,w) -> "Pre1("^(pathnamelist_string v)^(expr_string w)^")"
    | Pre2 v -> "Pre2("^(expr_string v)^")"
    | Pre3 (v,w) -> "Pre3("^(expr_string v)^(expr_string w)^")"
    | Post1 (v,w) -> "Post1("^(pathnamelist_string v)^(expr_string w)^")"
    | Post2 v -> "Post2("^(expr_string v)^")"
    | Post3 (v,w) -> "Post3("^(expr_string v)^(expr_string w)^")"
    | Inv1 (v,w) -> "Inv1("^(pathnamelist_string v)^(expr_string w)^")"
    | Inv2 v -> "Inv2("^(expr_string v)^")"
    | Inv3 (v,w) -> "Inv3("^(expr_string v)^(expr_string w)^")"
    | Constraint1 (v,w) -> "Constr1("^(expr_string v)^(expr_string w)^")"
    | Constraint2 (v,w) -> "Constr2("^(expr_string v)^(expr_string w)^")"
    | Constraint3 (v,w,x) -> "Constr3("^(expr_string v)^(expr_string w)^(expr_string x)^")"
    | Constraint4 (v,w) -> "Constr4("^(expr_string v)^(expr_string w)^")"
    | _ -> "UNDEF_TYPE"
;;

