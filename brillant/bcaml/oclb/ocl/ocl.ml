(* $Id$ *)

(* OCL Abstract Syntax Library *)

type unary_operator = Minus_op | Not ;;
type multiply_operator = Multiply | Divide ;;
type add_operator = Plus | Minus ;;
type relational_operator = Equal | Sup | Low | Supequal | Lowequal | Different ;;
type collection_kind = Set | Bag | Sequence | Collection ;;
type logical_operator = And | Or | Xor | Implies ;;
type stereotype = Pre | Post | Inv ;;
type constant = True | False

type path_name_list = 
    Name_lit of string
  | Type_lit of string
  | Number_lit of string
  | String_lit of string
  | Const of constant
  | Tlist of path_name_list * path_name_list
  | Path of path_name_list * path_name_list
  | Nlist of path_name_list * path_name_list ;;

type coll_kind = Set | Bag | Sequence | Collection ;;

type type_spec = 
    Simp_type of path_name_list
  | Coll_type of coll_kind * path_name_list  ;;

type expression =
    Log_exp1 of expression
  | Log_exp2 of logical_operator * expression * expression
  | Rel_exp1 of expression
  | Rel_exp2 of relational_operator * expression * expression
  | Add_exp1 of expression
  | Add_exp2 of add_operator * expression * expression
  | Mult_exp1 of expression 
  | Mult_exp2 of multiply_operator * expression * expression
  | Unary_exp1 of unary_operator * expression
  | Unary_exp2 of expression
  | Postf_exp3 of expression * expression
  | Postf_exp4 of expression * expression
  | Postf_exp5 of expression
  | Postf_exp6 of expression * expression
  | Prim_exp of path_name_list
  | If_exp of expression * expression * expression
  | Lit_coll1 of coll_kind
  | Lit_coll2 of coll_kind * expression
  | Coll_item_list1 of expression
  | Coll_item_list2 of expression * expression
  | Coll_item1 of expression
  | Coll_item2 of expression * expression
  | Prop_call1 of path_name_list
  | Prop_call2 of path_name_list
  | Prop_call3 of path_name_list * expression
  | Prop_call4 of path_name_list * expression
  | Prop_call5 of path_name_list * expression
  | Prop_call6 of path_name_list * expression
  | Prop_call7 of path_name_list * expression * expression
  | Prop_call8 of path_name_list * expression * expression
  | Select of expression
  | Collect of expression
  | Reject of expression
  | Iterate of expression
  | Exists of expression
  | Forall of expression

  | Size
  | Intersection of expression
  | Union of expression
  | Difference of expression
  | Symmdiff of expression
  | Is_empty
  | Is_notempty
  | Including of expression
  | Excluding of expression
  | Includes of expression
  | Includes_all of expression
  | Count
  | First
  | Last
  | At of expression
  | Append of expression
  | Prepend of expression
  | Ocltype
  | Ocliskindof of expression
  | Oclistypeof of expression
  | Oclastype of expression
  | Allinstances of path_name_list

  | Prop_call_par1
  | Prop_call_par2 of expression
  | Prop_call_par3 of expression * type_spec
  | Prop_call_par4 of expression * expression
  | Qualif of expression
  | Act_p_list of expression
  | Act_p_list1 of expression * expression
  | Decl1 of path_name_list * type_spec
  | Decl3 of path_name_list * path_name_list * type_spec * expression
  | Decl4 of path_name_list * type_spec * path_name_list * type_spec * expression
  | Context1 of expression
  | Context2 of type_spec
  | Pre1 of path_name_list * expression
  | Pre2 of expression
  | Pre3 of expression * expression
  | Post1 of path_name_list * expression
  | Post2 of expression
  | Post3 of expression * expression
  | Inv1 of path_name_list * expression
  | Inv2 of expression
  | Inv3 of expression * expression
  | Constraint1 of expression * expression
  | Constraint2 of expression * expression
  | Constraint3 of expression * expression * expression
  | Constraint4 of expression * expression
;;

type formal_param_list =
    Formal_par1 of string * type_spec
  | Formal_par2 of string * type_spec * formal_param_list ;;

type let_expression =
    Let_exp1 of string * expression
  | Let_exp2 of string * formal_param_list * expression
  | Let_exp3 of string * type_spec * expression
  | Let_exp4 of string * formal_param_list * type_spec * expression 
  | Let_exp_list of let_expression * let_expression ;;
