(*** $Id$ ***)





(** {5 Transformation d'UML/OCL vers B }
@author
@version
@see
*)



open Ocl
open Amn
open Abs_b_conc
(* open Char *)
(* open String *)
open Uml_abs





(*** ECRITURE DES ARBRES DE SYNTAXE ABSTRAITE ***)

(*** Traduction de l'arbre OCL en un chaîne de caractères ***)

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



(*** Traduction de l'arbre B en une chaîne de caractères ***)

(** ??? écriture des ensembles de base (-> incomplet ?) ??? *)	
let rec b_var_string b = 
  match b with
      Var2 u -> "Var2( "^u^" )"
    | Nat2 u -> "Nat2( "^u^" )"
    | _ -> failwith "b_var_string()"

(** ??? écriture des opérateurs (-> incomplet ?) ??? *)	
and b_op_string = function
    Card_b -> "Card_b"
  | Intersection_b -> "Intersection_b"
  | Union_b -> "Union_b"
  | Difference_b -> "Difference_b"
  | First_b -> "First_b"
  | Last_b -> "Last_b"
  | Vide -> "Vide"
  | Equal_b -> "Equal_b"
  | Sup_b -> "Sup_b"
  | Low_b -> "Low_b"
  | Supequal_b -> "Supequal_b"
  | Lowequal_b -> "Lowequal_b"
  | Different_b -> "Different_b"
  | Multiply_b -> "Multiply_b"
  | Divide_b -> "Divide_b"
  | Plus_b -> "Plus_b"
  | Minus_b -> "Minus_b"
  | And_b -> "And_b"
  | Or_b -> "Or_b"
  | Implies_b -> "Implies_b"
  | Not_b -> "Not_b"
  | Belong_b -> "Belong_b"
  | Inclusion_b -> "Inclusion_b"
  | _ -> failwith "b_op_string()"

(** écriture des expressions gauches *)
and b_exp_gauche b =
  match b with
      Ima (u,v) -> "Ima (Var("^(devar u)^") "^"Var("^(devar v)^") )"
    | Val u -> "Val ("^(devar u)^") "

(** écriture des expressions droites susceptibles de résulter de
la traduction d'une expression OCL en une expression B *)
and b_exp_string b =
  match b with
      Exp_rel(u,v,w) -> "Op_bin ("^(b_exp_string u)^(b_op_string v)^(b_exp_string w)^") "
    | Par_list a -> "Par_list ("
                    ^(list_string (separateur (List.map code_exp_droite a) ","))^" )"
    | Ima2(u,v) -> "Ima2 ("^(b_exp_string u)^(b_exp_string v)^") "
    | Ima3(u,v) -> "Ima3 ("^(b_exp_string u)^(b_exp_string v)^") "
    | Type_base(u) -> "Type_base ("^(b_var_string u)^") "
    | Op_bin(u,v,w) -> "Op_bin ("^(b_exp_string u)^(b_op_string v)^(b_exp_string w)^") "
    | Op_un(u,v) -> "Op_un ("^(b_op_string u)^"("^(b_exp_string v)^")"^") "
    | Empty_set -> "{}"
    | If_exp_b(u,v,w) -> "If_exp ("^(b_exp_string u)^(b_exp_string v)^(b_exp_string w)^") "
    | Def_set(u,v) ->
	"Def_set (("^(list_string (separateur (List.map devar u) " "))
	^")"^(b_exp_string v)^") "
    | Union_q (a,b,c) ->
	"Union_q ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Inter_q (a,b,c) ->
	"Inter_q ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Sum_g (a,b,c) ->
	"Sum_g( "^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Prod_g (a,b,c)  ->
	"Prod_g ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Forall_b(a,b,c) ->
	"Forall_b ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Exists_b(a,b,c) ->
	"Exists_b ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"    
    | _ -> "UNDEF_TYPE"

(** écriture des opérateurs utilisés dans la syntaxe des prédicats *)
and b_relation_string b =
  match b with
      Inclut -> "Inclut"
    | Inclut_ou_egale -> "Inclut_ou_egale"
    | Appartient -> "Appartient"
    | Different -> "Different"
    | Egale -> "Egale"
    | Est_def -> "Est_def"
    | Inferieure -> "Inferieure"
    | No_appart -> "No_appart"
    | Intersection -> "Intersection"

(** écriture des prédicats *)
and b_pred_string b =
  match b with
      Predicat u -> "Predicat ("^(b_exp_string u)^") "
    | Predicat1 (u,v,w) -> "Predicat1 ("^(b_exp_string u)
                           ^(b_relation_string v)^(b_exp_string w)^") "
    | Qlq (u,v,w) -> "Quelquesoit ("^(list_string (separateur (List.map devar u) ","))
                     ^(b_pred_string v)^(b_pred_string w)^") "
    | EXT (u,v,w) -> "Exists ("^(list_string (separateur (List.map devar u) ","))
                     ^(b_pred_string v)^(b_pred_string w)^") "
    | AND (u,v) -> "AND ("^(b_pred_string u)^(b_pred_string v)^") "
    | _ -> failwith "b_pred_string()"

(** écriture des alias *)
and b_def_string b =
  match b with
      Definition1 (u,v) -> (b_exp_gauche u)^(b_exp_string v)
    | Definition2 u -> b_pred_string u

(** écriture des opérations *)
and b_oper_string (Oper (c,d,e,Pre f,g)) =
  let u = match c with 
      [] -> "\n\tListe()"
    | _ -> "\n\tListe ("^(list_string
           (separateur (List.map (fun x -> "(Var "^x^")") (List.map devar c)) " "))^" )"
  and v = match e with
      [] -> "\n\tListe()"
    | _ -> "\n\t	Liste ("^(list_string
           (separateur (List.map (fun x -> "(Var "^x^")") (List.map devar e)) " "))^" )"
  and w = match f with
      [] -> "\n\tPre()"
      | _ -> "\n\tPre ("^(list_string
             (separateur (List.map b_pred_string f) " "))^" )"
  and x = "Sub" (* b_sub_string g *)
  in 
    "\n\tOper ("^u^"Var("^(devar d)^")"^v^w^x^" )"

(** écriture d'une machine B *)
and b_const_string b =
  match b with
      Mache(a, Sets c, Uses d, Extendes e, Includes f, Promote g, Definition  h,
	    Variables i, Invariant j, Initialisation k, Operation l) ->
	"Machine (\n\t"^
	"Var ("^(devar a)^")\n"^
(*
	"Sets ("^(list_string (separateur (List.map devar c) " "))^")\n\t"^
*)
        "SETS\n"^(entree (separateur (List.map codage_sets c) " ^"))^"\n"^
	"Uses ("^(list_string (separateur (List.map devar d) " "))^")\n\t"^
	"Extends ("^(list_string (separateur (List.map devar e) " "))^")\n\t"^
	"Includes ("^(list_string (separateur (List.map devar f) " "))^")\n\t"^
	"Promote ("^(list_string (separateur (List.map devar g) " "))^")\n\t"^
	"Definition ("^(list_string (separateur (List.map b_def_string h) " "))^")\n\t"^
	"Variables ("^(list_string (separateur (List.map devar i) " "))^")\n\t"^
	"Invariant ("^(list_string (separateur (List.map b_pred_string j) " "))^")\n\t"^
	"Initialisation (" (* ??? *) ^")\n\t"^
	"Operations ("^(list_string (separateur (List.map b_oper_string l) " "))^")\n         )"
    | Refinement(_,_,_,_,_,_,_,_,_,_,_,_) -> failwith "b_const_string()"
	


(*** Passage de la syntaxe abstraite à la syntaxe concrète B ***)

(** décompilation d'une expression droite *)
let rec b_abs_conc b =
  match b with
      Exp_rel _ | Ran _ | Inv _ | Dom _ | Rel _ | Tuple _ | Ens _ | Type_base _
    | Ima2 _ | Ima3 _ | Op_bin _ | Op_un _ | If_exp_b _ | Def_set _ |  Union_q _
    | Inter_q _ | Sum_g _ | Prod_g _ | Forall_b _ | Exists_b _ -> code_exp_droite b
    | _ -> failwith "b_abs_conc()"

(** décompilation d'une machine B *)
and b_abs_constraint b =
  match b with
      Mache _ -> string_machine b  
    | _ -> failwith "b_abs_constraint()"
;;





(*** REGLES DE TRANSFORMATION UML/OCL -> B ***)

let model_classes = ref []            (* liste des classes du modèle *)
let model_assocs = ref []             (* liste des associations du modèle *)
let model_sys = ref (Model("",[],[])) (* classes + associations *)



(*** Arbre de syntaxe abstraite B (UML2B) ***)

(** ??? teste si une expression OCL désigne un attribut
faisant partie de la liste des classes du modèle ??? *)
let rec is_attribute u =
  match u with
      Prim_exp(Ocl.Name_lit a) 
    | Prop_call2 (Ocl.Name_lit a) -> 
	begin match find_attrib2(a,!(model_classes)) with 
	    Attribute("",_,_,_) -> false
	  | _ -> true
	end
    | _ -> false

(** ??? teste si une expression OCL désigne un attribut
(faisant partie de la liste des classes du modèle)
dont la multiplicité est 1 ou 0..1 ??? *)
and mult_un_zero u =
  match u with 
      Prim_exp(Ocl.Name_lit a) 
    | Prop_call2 (Ocl.Name_lit a) -> 
	let Attribute(b,c,d,e) = find_attrib2(a,!(model_classes)) in
	  (c=Multiplicity(Range("1","")) or c=Multiplicity(Range("0","1")))
    | _ -> false

(** ??? teste si une expression OCL fait référence à un rôle
(faisant partie de la liste des associations du modèle)
dont la multiplicité est 1 ou 0..1 ??? *)
and is_unary u =
  match u with 
      Prim_exp(Ocl.Name_lit v) 
    | Prop_call2 (Ocl.Name_lit v) ->
	let (x,y) = find_assoc(v,!(model_assocs)) in 
	  begin match y with
	      Multiplicity(Range("1","")) | Multiplicity(Range("0","1")) -> true
	    | _ -> false
	  end
    | _ -> false

(** ??? *)
and find_assoc_end u =
  match u with
      Prim_exp (Ocl.Name_lit v) ->
	let (x,y) = find_assoc(v,!(model_assocs)) in 
	  begin match x with 
	      "" -> ocl_b_nlit (Ocl.Name_lit (v))
	    | _ -> ocl_b_nlit (Ocl.Name_lit (x))
	  end
    | Prop_call2 (Ocl.Name_lit v) ->
	let (x,y) = find_assoc(v,!(model_assocs)) in 
	  begin match x with 
	      "" -> Val_av(ocl_b_nlit (Ocl.Name_lit (v)))
	    | _ -> Val_av(ocl_b_nlit (Ocl.Name_lit (x)))
	  end
    | Prop_call4 _ -> ocl_b u
    | _ -> failwith "find_assoc_end()"

(** convertit une expression OCL en une expression B *)
and ocl_b ocl =
  (** traduction des opérations sur collection et des expressions de requête OCL *)
  let map_property (u,v) =
    (* équivalence des opérations sur une collection OCL
    et des opérateurs B ensemblistes ou sur les suites *)
    let map_op = function
	Ocl.Size  -> Card_b (* MG qchose comme B.Card *)
      | Ocl.Intersection _ -> Intersection_b (* MG qchose comme B.Inter *)
      | Ocl.Union _ -> Union_b (* MG qchose comme B.Union *)
      | Ocl.Difference _ -> Difference_b (* MG etc *)
      | Ocl.Including _ -> Union_b
      | Ocl.Excluding _ -> Difference_b
      | Ocl.Count -> Card_b
      | Ocl.First -> First_b
      | Ocl.Last -> Last_b
      | Ocl.At _ -> At_b
      | Ocl.Append _ -> Append_b
      | Ocl.Prepend _ -> Prepend_b
      | _ -> failwith "map_property()"
    in
      match u with
	  Ocl.Intersection a 
	| Ocl.Union a 
	| Ocl.Difference a 
	    -> Op_bin (ocl_b v,map_op u,ocl_b a)
	| Ocl.Including a -> Op_bin (ocl_b v,map_op u, Ens(ocl_b a))
	    (* Reformulation / mise en évidence des règles de transformation ?
	       let v1 = ocl_b v in
	       let a1 = ocl_b a in
	       let u1 = map_op u
	       Op_bin (v1, u1, Ens a1)
	    *)
	| Ocl.Size 
	| Ocl.Count 
	| Ocl.First 
	| Ocl.Last 
	    -> Op_un (map_op u,ocl_b v)
	| Ocl.Is_empty -> Op_bin (ocl_b v, Equal_b, Empty_set)
	| Ocl.Is_notempty -> Op_bin (ocl_b v, Different_b, Empty_set)
	| Ocl.Includes a -> Op_bin (ocl_b a, Belong_b, ocl_b v)
	| Ocl.Includes_all a -> Op_bin (ocl_b a, Inclusion_b, ocl_b v)
	| Ocl.Select  a -> get_obj();ocl_b_select (a,v)
	| Ocl.Reject a -> get_obj();ocl_b_reject (a,v)
	| Ocl.Collect a -> get_obj();ocl_b_collect2 (a,v)
	| Ocl.Iterate a -> get_obj();ocl_b_iterate (a,v)
	| Ocl.Exists a -> get_obj();ocl_b_exists (a,v)
	| Ocl.Forall a -> get_obj();ocl_b_forall (a,v)
	| _ -> failwith "map_property()"

  (** traduction des opérateurs relationnels (=, >, <, >=, <=, <>) *)
  and map_rel_exp (u,v,w) =
    let map_op2 = function
	Ocl.Equal -> Equal_b (*MG B.Equal *) 
      | Ocl.Sup -> Sup_b
      | Ocl.Low -> Low_b
      | Ocl.Supequal -> Supequal_b
      | Ocl.Lowequal -> Lowequal_b
      | Ocl.Different -> Different_b
    in
      match u with
	  Ocl.Equal 
	| Ocl.Sup 
	| Ocl.Low 
	| Ocl.Supequal 
	| Ocl.Lowequal 
	| Ocl.Different
	    -> Op_bin (ocl_b v, map_op2 u, ocl_b w)
	| _ -> failwith "map_rel_exp()"

  (** traduction des opérateurs logiques binaires: et, ou, => *)
  and map_log_exp (u,v,w) =
    let map_op2 = function
	Ocl.And -> And_b
      | Ocl.Or -> Or_b
      | Ocl.Implies -> Implies_b
      | Ocl.Xor -> failwith "map_op2(Xor)" (* ??? (comment traduire XOR en B ?) ??? *)
    in
      match u with
	  Ocl. And | Ocl.Or | Ocl.Implies ->
	    Op_bin (ocl_b v, map_op2 u, ocl_b w)
	| _ -> failwith "map_log_exp()"

  (** traduction des opérateurs additifs (addition et soustraction binaire) *)
  and map_add_exp (u,v,w) =
    let map_op2 = function
	Ocl.Plus -> Plus_b
      | Ocl.Minus -> Minus_b
    in
      match u with
	  Ocl. Plus | Ocl.Minus ->
	    Op_bin (ocl_b v, map_op2 u, ocl_b w)
	(* | _ -> failwith"map_add_exp()" *)

  (** traduction des opérateurs multiplicatifs (multiplication et division) *)
  and map_mult_exp (u,v,w) =
    let map_op2 = function
	Ocl.Multiply -> Multiply_b
      | Ocl.Divide -> Divide_b
    in
      match u with
	  Ocl.Multiply | Ocl.Divide ->
	    Op_bin (ocl_b v, map_op2 u, ocl_b w)
	(* | _ -> failwith "map_mult_exp()" *)

  (** traduction des opérateurs unaires (moins unaire et négation logique) *)
  and map_unary_exp (u,v,w) =
    match u with
	Ocl.Not -> Op_un (Not_b, ocl_b v)
      | Ocl.Minus_op -> Op_un (Minus_b, ocl_b v)
(*MG      | _ -> failwith "map_unary_exp()" *)

  in
    (* traduction des expressions OCL composées *)
    match ocl with
	If_exp (a,b,c) -> If_exp_b (ocl_b a,ocl_b b,ocl_b c)
      | Rel_exp2 (a,b,c) -> map_rel_exp (a,b,c)
      | Log_exp2 (a,b,c) -> map_log_exp (a,b,c)
      | Add_exp2 (a,b,c) -> map_add_exp (a,b,c)
      | Mult_exp2 (a,b,c) -> map_mult_exp (a,b,c)
      | Unary_exp1 (a,b) -> map_unary_exp (a,b,())
      | Prop_call_par2 a -> ocl_b a
      | Postf_exp3 (a,b) -> 
	  begin match b with
	      Prop_call4 (c,d) ->
		Ima2 (find_assoc_end (Prim_exp c), Par_list([ocl_b d;ocl_b a]))
	    | _ -> 
		if is_attribute(b) then 
		  if mult_un_zero(b) then Ima2 (ocl_b b,ocl_b a)
		  else Ima3 (ocl_b b,Ens(ocl_b a))
		else
		  if is_unary(b) then Ima2 (find_assoc_end b,ocl_b a)
		  else Ima3 (find_assoc_end b,Ens(ocl_b a))
	  end
      | Postf_exp4 (a,b) -> map_property (b,a)
      | Allinstances a -> Type_base(Var2(class_var a))
      | Prim_exp a ->
	  begin match a with
	      Ocl.Name_lit b -> ocl_b_nlit a
	    | Number_lit b -> Type_base(Nat2 b)
	    | String_lit b -> Type_base(Var2 b)
	    | Const b -> Type_base(Var2 (ocl_b_const b))
	    | _ -> ocl_b_nlit a
	  end
      | Prop_call2 a ->
	  begin match a with
	      Ocl.Name_lit b -> Val_av(ocl_b_nlit a)
	    | Number_lit b -> Val_av(Type_base(Nat2 b))
	    | String_lit b -> Val_av(Type_base(Var2 b))
	    | _ -> Val_av(ocl_b_nlit a)
	  end
      | Prop_call4 (a,b) -> Ima2 (find_assoc_end (Prim_exp a),ocl_b b)
      | _ -> failwith "ocl_b()"

(** traduction des constantes booléennes *)
and ocl_b_const v =
  match v with
      True -> "true"
    | False -> "false"

(** ??? *)
and ocl_b_nlit v =
  match v with
      Ocl.Name_lit u ->
	begin match String.length(u) with
	    1 -> Type_base(Var2 (u^u))
	  | _ -> Type_base(Var2 u)
	end
    | Path (u,w) -> ocl_b_nlit u
    | _ -> failwith ("ocl_b_nlit("^(pathnamelist_string v)^")")

(** ??? *)
and ocl_b_decl ocl =
  let rec ocl_b_nlist (u,v) =
    match u with
	Ocl.Name_lit w -> Predicat1(ocl_b_nlit u,Appartient,Type_base(Var2 (class_var v)))
      | Nlist (x,y) -> AND (ocl_b_nlist(x,v),ocl_b_nlist(y,v))
      | _ -> failwith "ocl_b_nlist()"
  in	      
    match ocl with
	Decl1 (a,Simp_type b) -> ocl_b_nlist (a,b) 
      | Act_p_list1 (a,b) -> AND (ocl_b_decl a, ocl_b_decl b)
      | _ -> failwith "ocl_b_decl()"

(** ??? *)
and ocl_b_decl2 ocl =
  let rec ocl_b_nlist (u,v) =
    match u with
	Ocl.Name_lit w -> Exp_rel (ocl_b_nlit u,Belong_b,Type_base(Var2 (class_var v)))
      | Nlist (x,y) ->  Exp_rel (ocl_b_nlist(x,v),And_b,ocl_b_nlist(y,v))
      | _ -> failwith "ocl_b_nlist()"
  in	      
    match ocl with
	Decl1 (a,Simp_type b) -> ocl_b_nlist (a,b) 
      | Decl4 (a,Simp_type b,_,_,_) -> ocl_b_nlist (a,b)
      | Act_p_list1 (a,b) -> Exp_rel (ocl_b_decl2 a,And_b,ocl_b_decl2 b)
      | _ -> failwith "ocl_b_decl2()"

(** ??? *)
and map_decl_prop (c,d) =
  let rec ocl_b_nlist (u,v) =
    match u with
	Ocl.Name_lit w -> Exp_rel (ocl_b_nlit u,Belong_b,ocl_b v)
      | Nlist (x,y) -> Exp_rel (ocl_b_nlist(x,v),And_b,ocl_b_nlist(y,v))
      | _ -> failwith "ocl_b_nlist()"
  in	      
    match c with
	Decl1 (a,Simp_type b) -> ocl_b_nlist (a,d) 
      | Decl3 (a,_,_,_) -> ocl_b_nlist (a,d)
      | Decl4 (a,_,_,_,_) -> ocl_b_nlist (a,d)
      | Prim_exp a -> ocl_b_nlist (a,d)
      | Act_p_list1 (a,b) -> Exp_rel (map_decl_prop(a,d),And_b,map_decl_prop(b,d))
      | _ -> failwith "map_decl_prop()"

(** ??? retourne un identificateur ??? *)
and get_id w =
    match w with
	Type_lit x -> x
      | Tlist (x,y) -> get_id x
      | _ -> failwith "get_id()"

(** conversion des types simples et des types collection *)
and ocl_b_typespec ocl =
  match ocl with
      Simp_type a -> 
	begin match get_id a with
	  | "Integer" -> Var2 ("INTEGER")
	  | "String" -> Var2 ("STRING")
	  | "Natural" -> Var2 ("NATURAL")
	  | "Real" -> Var2("INTEGER")     (* pas d'ensemble de réels en B *)
	  | _ -> Var2 (get_id a)
	end
    | Coll_type (a,b) -> 
	begin match a with
	    Set | Collection | Bag -> POW(Var2 (get_id b))
	  | Sequence -> SEQ(Var2 (get_id b))
	end

(*MG     | _ -> failwith "ocl_b_typespec()" *)


(** fonction qui créé un nouvel identificateur
@param un identificateur (chaîne de caractères)
@return un nouvel identificateur, composé de 2 lettres minuscules :
@return - on double la lettre si l'identificateur de départ ne comporte qu'une seule lettre
@return - sinon, on retourne les deux premières lettres de l'identificateur de départ  *)

and new_ident v = 
  let x = get_id v 
  in 
    match String.length(x) with
	1 -> Char.escaped(Char.lowercase(x.[0]))^Char.escaped(Char.lowercase(x.[0])) 
      | _ -> Char.escaped(Char.lowercase(x.[0]))^Char.escaped(Char.lowercase(x.[1]))

(** ??? *)
and class_var v =
  let x = get_id v
  in 
    match x with
	"Integer" -> "INTEGER"
      | "String" -> "STRING"
      | "Natural" -> "NATURAL"
      | "Real" -> "INTEGER"    (* pas d'ensemble de réels en B *)
      | _ ->                   (* types non prédéfinis *)
	  begin match String.length(x) with
	      1 -> x.[0]<-Char.lowercase(x.[0]);x^x
	    | _ -> x.[0]<-Char.lowercase(x.[0]);x
	  end

(** ??? *)
and get_vars v =
  let rec get_vars_nlist u =
    match u with
	    Ocl.Name_lit w -> if String.length(w)=1 then [Var (w^w)] else [Var w]
	  | Nlist (x,y) -> (get_vars_nlist x)@(get_vars_nlist y)
	  | _ -> failwith "get_vars_nlist()"
  in
    match v with
	Decl1 (a,_) -> get_vars_nlist a 
      | Decl3 (a,_,_,_) -> get_vars_nlist a
      | Decl4 (a,_,_,_,_) -> get_vars_nlist a
      | Act_p_list1 (a,b) -> (get_vars a)@(get_vars b)
      | Prim_exp a -> get_vars_nlist a
      | _ -> []

(** convertit une contrainte OCL en une machine B, en remplissant :
- soit la clause INVARIANT, si la contrainte est un invariant
- soit la clause OPERATIONS, si la contrainte est une pré- ou une post-condition *)
and ocl_b_constraint ocl =
  (** ??? renvoit un nom ? *)
  let rec get_name = function
      (Path (Ocl.Name_lit v,_)) -> v 
    | _ -> failwith "get_name()"

  (** ??? renvoit un type ??? *)
  and get_type = function
      (Path (_,v)) -> v
    | _ -> failwith "get_type()"

  (** ??? crée un nouvel identificateur B  ??? *)
  and new_obj u = Var (new_ident(get_type u)) 

  (** ??? *)
  and obj_var u = class_var(get_type u)

  (** invariant de typage en B *)
  and obj_type u =  Predicat1(Type_base(Var2 (new_ident(get_type u))),
			      Appartient,Type_base(Var2 (obj_var u)))

  (** conversion du contexte de la contrainte *)
  and eval_context (a,b) =
    match a with
	Context2 (Simp_type c) ->
	  let new_exp = map_self_context(c,b)
	  and new_id = new_ident c			     
	  and new_var = class_var c in
	    init_obj();
	    begin match new_exp with
		Inv2 c ->
		  Qlq ( [Var new_id],
			Predicat1(Type_base(Var2 new_id),Appartient,Type_base(Var2 new_var)),
			Predicat(ocl_b c) )
	      | Inv1 (c,d) -> 
		  Qlq ( [Var new_id],
			Predicat1(Type_base(Var2 new_id),Appartient,Type_base(Var2 new_var)),
			Predicat(ocl_b d) )
	      | Inv3 (c,d) -> 
		  AND(eval_context(a,c),eval_context(a,d))
	      | _ -> failwith "eval_context()"
	    end
      | _ -> failwith "eval_context()"

  (** conversion d'une pré-condition OCL *)
  and eval_pre (a,b,i) =
    (** ??? retourne le prédicat B correspondant à une pré-condition OCL ??? *)
    let rec get_pre (u,v) =
      let new_exp = map_self_context(get_type u,v) 
      in
	match new_exp with
	    Pre2 w -> Predicat(ocl_b w)
	  | Pre1 (w,x) -> Predicat (ocl_b x)
	  | Pre3 (w,x) -> AND(get_pre(u,w),get_pre(u,x))
	  | _ -> failwith "get_pre()"

    (** ??? *)
    and post(u,v,w) =
      match w with
	  [] -> SKIP
	| [x] -> get_post(u,v,x)
	| _ -> failwith "post()"
    in
      match a with
	  Context1 (Prop_call4 (c,d)) -> 
	    begin match d with
		Prop_call_par1 ->
		  Oper ( [],
			 Var(get_name c),
			 [new_obj c],
			 Pre((obj_type c)::[get_pre (c,b)]),
			 post(c,d,i) )
	      | Prop_call_par2 e ->
		  Oper ( [],
			 Var(get_name c),
			 (new_obj c)::(get_vars e),
			 Pre((obj_type c)::[AND(ocl_b_decl e,get_pre(c,b))]),
			 post(c,d,i) )
	      | Prop_call_par3 (e,f) ->
		  begin match e with
		      Prop_call_par1 ->
			Oper ( [Var "res"],
			       Var(get_name c),
			       [new_obj c],
			       Pre((obj_type c)::[get_pre(c,b)]),
			       post(c,d,i) )
		    | Decl1 (g,h) -> 
			Oper ( [Var "res"],
			       Var(get_name c),
			       (new_obj c)::(get_vars e),
			       Pre((obj_type c)::[AND(ocl_b_decl e,get_pre(c,b))]),
			       post(c,d,i) )
		    | Act_p_list1 (g,h) ->
			Oper ( [Var "res"],
			       Var(get_name c),
			       (new_obj c)::(get_vars e),
			       Pre((obj_type c)::[AND(ocl_b_decl e,get_pre(c,b))]),
			       post(c,d,i) )
		    | _ -> failwith "eval_pre()"
		  end
	      | _ -> failwith "eval_pre()"
	    end
	| _ -> failwith "eval_pre()"

  (** ??? *)
  and get_result (c,d) = 
    match c with
	Prop_call_par1 | Prop_call_par2 _ -> []
      | Prop_call_par3 (e,f) -> 
	  begin match get_res d with
	      Empty_set ->
		[Dev_tq ( [Var "res"],
			  Op_bin(Type_base(Var2 "res"),
				 Belong_b,
				 Type_base(ocl_b_typespec f)) )]
	    | g -> 
		[Dev_tq ( [Var "res"],
			  Op_bin(Op_bin(Type_base(Var2 "res"),
					Belong_b,
					Type_base(ocl_b_typespec f)),
				 And_b,
				 g) )]
	  end
      | _ -> failwith "get_result()"

  (** ??? *)
  and pred_subst u = 
    match get_subst_pred u with
	Empty_set -> []
      | v -> let w = get_subst_vars v in [Dev_tq(w,Op_bin(get_type_vars(w),And_b,v))]

  (** retourne l'expression d'une post-condition *)
  and get_exp post = 
    match post with
	Post2 c -> c 
      | Post1 (c,d) -> d 
      | Post3 (c,d) -> Log_exp2 (And,get_exp c,get_exp d)
      | _ -> failwith "get_exp()"

  (** ??? retourne le prédicat B correspondant à une post-condition OCL ??? *)
  and get_post (u,v,w) =
    let new_exp =
      begin
	set_context(get_id(get_type u));
	map_self_context(get_type u,w)
      end
    in
      match new_exp with
	  Post2 x -> Parallel(pred_subst x@get_result (v,x))
	| Post1 (x,y) -> Parallel(pred_subst y@get_result (v,y))	
	| Post3 (x,y) -> Parallel(pred_subst (get_exp new_exp)@get_result (v,get_exp new_exp))
	| _ -> failwith "eval_post()"

  (** conversion d'une post-condition OCL *)
  and eval_post (a,b) =
    match a with
	Context1 (Prop_call4 (c,d)) -> 
	  begin match d with
	      Prop_call_par1 ->
		Oper ( [],
		       Var(get_name c),
		       [new_obj c],
		       Pre[obj_type c],
		       get_post(c,d,b) )
	    | Prop_call_par2 e ->
		Oper ( [],
		       Var(get_name c),
		       (new_obj c)::(get_vars e),
		       Pre((obj_type c)::[ocl_b_decl e]),
		       get_post(c,d,b) )
	    | Prop_call_par3 (e,f) ->
		begin match e with
		    Prop_call_par1 ->
		      Oper ( [Var "res"],
			     Var(get_name c),
			     [new_obj c],
			     Pre[obj_type c],
			     get_post(c,d,b) )
		  | Decl1 (g,h) ->
		      Oper ( [Var "res"],
			     Var(get_name c),
			     (new_obj c)::(get_vars e),
			     Pre((obj_type c)::[ocl_b_decl e]),
			     get_post(c,d,b) )
		  | Act_p_list1 (g,h) ->
		      Oper ( [Var "res"],
			     Var(get_name c),
			     (new_obj c)::(get_vars e),
			     Pre((obj_type c)::[ocl_b_decl e]),
			     get_post(c,d,b) )
		  | _ -> failwith "eval_post()"
		end
	    | _ -> failwith "eval_post()"
	  end
      | _ -> failwith "eval_post()"

  in
    match ocl with
	Constraint4 (a,b) -> 
	  Mache ( def_ident "OCL", Sets [], Uses [], Extendes [], Includes [], Promote[],
		  Definition [], Variables [], Invariant [eval_context (a,b)],
		  Initialisation(Parallel []), Operation [] )
      | Constraint1 (a,b) -> 
	  Mache ( def_ident "OCL", Sets [], Uses [], Extendes [], Includes [], Promote[],
		  Definition [], Variables [], Invariant [],
		  Initialisation(Parallel []), Operation [eval_pre(a,b,[])] )
      | Constraint2 (a,b) ->
	  Mache ( def_ident "OCL", Sets [], Uses [], Extendes [], Includes [], Promote[],
		  Definition [], Variables [], Invariant [],
		  Initialisation(Parallel []), Operation [eval_post(a,b)] )
      | Constraint3 (a,b,c) -> 
	  Mache ( def_ident "OCL", Sets [], Uses [], Extendes [], Includes [], Promote[],
		  Definition [], Variables [], Invariant [],
		  Initialisation(Parallel []), Operation [eval_pre(a,b,[c])] )
      | _ -> failwith "ocl_b_constraint()"



(*** Fonctions auxiliaires (UML2B) ***)

and obj = ref 0 (* compteur d'objets d'une collection *)

(** ajoute un objet à la collection *)
and get_obj() = incr obj

(** vide une collection d'objets *)
and init_obj() =
  if !obj=0 then ()
  else
    begin
      decr obj;
      init_obj()
    end

(** écrit le numéro du dernier objet ajouté *)
and obj_n() = "obj"^string_of_int(!obj)


and context = ref "" (* contexte d'une contrainte OCL *)

(** retourne le contexte de la contrainte OCL *)
and get_context() = !context

(** assigne le contexte de la contrainte OCL *)
and set_context(ctx) = context := ctx

(** ??? *)
and context_from_type u =
  match u with
      Type_lit a -> a
    | Tlist (a,b) -> context_from_type a
    | _ -> failwith "context_from_type()"

(** ??? remplace les occurrences du mot-clé 'self' dans une expression OCL,
en fonction du contexte de la contrainte ??? *)
and map_self_context (u,v) = 
  let rec map_self_pnlist (u,v) =
    match v with
	Ocl.Name_lit a ->
	  if a="self" then Ocl.Name_lit (new_ident u)
	  else
	    if a="result" then Ocl.Name_lit "res"
	    else v
      | Tlist (a,b) -> Tlist (map_self_pnlist (u,a),map_self_pnlist (u,b))
      | Path (a,b) -> Path (map_self_pnlist (u,a),map_self_pnlist (u,b))
      | Nlist (a,b) -> Nlist (map_self_pnlist (u,a),map_self_pnlist (u,b))
      | _ -> v
  in
    match v with
	Inv1 (a,b) -> Inv1 (a,map_self_context (u,b))
      | Inv2 a -> Inv2 (map_self_context (u,a))
      | Inv3 (a,b) -> Inv3 (map_self_context (u,a),map_self_context (u,b))
      | Log_exp2 (a,b,c) -> Log_exp2 (a,map_self_context (u,b),map_self_context (u,c))
      | Rel_exp2 (a,b,c) -> Rel_exp2 (a,map_self_context (u,b),map_self_context (u,c))
      | Add_exp2 (a,b,c) -> Add_exp2 (a,map_self_context (u,b),map_self_context (u,c))
      | Mult_exp2 (a,b,c) -> Mult_exp2 (a,map_self_context (u,b),map_self_context (u,c))
      | Unary_exp1 (a,b) -> Unary_exp1 (a,map_self_context (u,b))
      | Postf_exp3 (a,b) -> Postf_exp3 (map_self_context (u,a),map_self_context (u,b))
      | Postf_exp4 (a,b) -> Postf_exp4 (map_self_context (u,a),map_self_context (u,b))
      | Prim_exp a -> Prim_exp (map_self_pnlist (u,a))
      | If_exp (a,b,c) ->
	  If_exp (map_self_context (u,a),map_self_context (u,b),map_self_context (u,c))
      | Prop_call2 a ->
	  Prop_call2 (map_self_pnlist (u,a))
      | Prop_call3 (a,b) ->
	  Prop_call3 (map_self_pnlist (u,a),map_self_context (u,b))
      | Prop_call4 (a,b) ->
	  Prop_call4 (map_self_pnlist (u,a),map_self_context (u,b))
      | Prop_call5 (a,b) ->
	  Prop_call5 (map_self_pnlist (u,a),map_self_context (u,b))
      | Prop_call6 (a,b) ->
	  Prop_call6 (map_self_pnlist (u,a),map_self_context (u,b))
      | Prop_call7 (a,b,c) ->
	  Prop_call7 (map_self_pnlist (u,a),map_self_context (u,b),map_self_context (u,c))
      | Prop_call8 (a,b,c) ->
	  Prop_call8 (map_self_pnlist (u,a),map_self_context (u,b),map_self_context (u,c))
      | Select a -> Select (map_self_context (u,a))
      | Collect a -> Collect (map_self_context (u,a))
      | Reject a -> Reject (map_self_context (u,a))
      | Iterate a -> Iterate (map_self_context (u,a))
      | Exists a -> Exists (map_self_context (u,a))
      | Forall a -> Forall (map_self_context (u,a))
      | Ocl.Intersection a -> Ocl.Intersection (map_self_context (u,a))
      | Union a -> Union (map_self_context (u,a))
      | Difference a -> Difference (map_self_context (u,a))
      | Symmdiff a -> Symmdiff (map_self_context (u,a))
      | Including a -> Including (map_self_context (u,a))
      | Excluding a -> Excluding (map_self_context (u,a))
      | Ocl.Includes a -> Ocl.Includes (map_self_context (u,a))
      | Includes_all a -> Includes_all (map_self_context (u,a))
      | At a -> At (map_self_context (u,a))
      | Append a -> Append (map_self_context (u,a))
      | Prepend a -> Prepend (map_self_context (u,a))
      | Ocliskindof a -> Ocliskindof (map_self_context (u,a))
      | Oclistypeof a -> Oclistypeof (map_self_context (u,a))
      | Oclastype a -> Oclastype (map_self_context (u,a))
      | Prop_call_par2 a ->
	  Prop_call_par2 (map_self_context (u,a))
      | Prop_call_par3 (a,b) ->
	  Prop_call_par3 (map_self_context (u,a),b)
      | Prop_call_par4 (a,b) ->
	  Prop_call_par4 (map_self_context (u,a),map_self_context (u,b))
      | Qualif a -> Qualif (map_self_context (u,a))
      | Act_p_list1 (a,b) -> Act_p_list1 (map_self_context (u,a),map_self_context (u,b))
      | Decl1 (a,b) ->
	  Decl1 (map_self_pnlist (u,a),b)
      | Decl3 (a,b,c,d) ->
	  Decl3 (map_self_pnlist (u,a),map_self_pnlist (u,b),c,map_self_context (u,d))
      | Decl4 (a,e,b,c,d) ->
	  Decl4 (map_self_pnlist (u,a),e,map_self_pnlist (u,b),c,map_self_context (u,d))
      | Pre1 (a,b) -> Pre1 (map_self_pnlist (u,a),map_self_context (u,b))
      | Pre2 a -> Pre2 (map_self_context (u,a))
      | Pre3 (a,b) -> Pre3 (map_self_context (u,a),map_self_context (u,b))
      | Post1 (a,b) -> Post1 (map_self_pnlist (u,a),map_self_context (u,b))
      | Post2 a -> Post2 (map_self_context (u,a))
      | Post3 (a,b) -> Post3 (map_self_context (u,a),map_self_context (u,b))
      | _ -> v

(** effectue la conjonction logique d'une liste d'expressions *)
and and_list v =
  match v with
      [] -> Empty_set
    | a::[] -> a
    | a::b -> Op_bin(a,And_b,and_list b)

(** ??? *)
and get_subst_pred v =
  let rec subst_pred v =
    match v with
	Log_exp2 (Ocl.And,b,c) -> (subst_pred b)@(subst_pred c)
      | Prop_call_par2 a -> subst_pred a
      | _ -> if not(is_res v) then [ocl_b v] else []
  in
    and_list(subst_pred v)

(** élimine les doublons d'une liste *)
and elim_doubles v =
  let rec elim (v,w) =
    match w with
	[] -> []
      | a::b -> if a=v then elim(v,b) else a::elim(v,b) 
  in
    match v with
	[] -> []
      | a::b -> a::elim_doubles(elim(a,b))

(** ??? *)
and get_type_vars v =
  let rec type_vars v =
    match v with
	[] -> []
      | (Var a)::b -> get_type(!(model_sys),a,!context)@type_vars b
  in
    and_list(type_vars v)

(** ??? *)
and get_subst_vars v =
  let rec subst_vars v =
    match v with
	Exp_rel (a,b,c) -> get_subst_vars a@get_subst_vars c
      | Type_base a -> 
	  begin match a with
	      Var2 b ->
		if is_property_of(!(model_sys),b,!context) then [Var b]
		else []
	    | _ -> []
	  end
      | Val_av a -> get_subst_vars a
      | Dom a -> get_subst_vars a
      | Inv a -> get_subst_vars a
      | Ens a -> get_subst_vars a
      | Rel(a,b,c) -> get_subst_vars a@get_subst_vars c
      | Tuple(a,b) -> get_subst_vars a@get_subst_vars b
      | Ima2(a,b) | Ima3(a,b) -> get_subst_vars a@get_subst_vars b
      | Op_bin(a,b,c) -> get_subst_vars a@get_subst_vars c
      | Op_un(a,b) -> get_subst_vars b
      | Def_set(a,b) -> get_subst_vars b
      | Union_q (a,b,c) -> get_subst_vars b@get_subst_vars c
      | Inter_q (a,b,c) -> get_subst_vars b@get_subst_vars c
      | Sum_g (a,b,c) -> get_subst_vars b@get_subst_vars c
      | Prod_g (a,b,c) -> get_subst_vars b@get_subst_vars c
      | Forall_b(a,b,c) -> get_subst_vars b@get_subst_vars c
      | Exists_b(a,b,c) -> get_subst_vars b@get_subst_vars c
      | _ -> failwith "get_subst_vars()"
  in 
    elim_doubles(subst_vars v)

(** ??? *)
and get_res v =
  match v with
      Log_exp2 (Ocl.And,b,c) -> 
	begin match (get_res b,get_res c) with
	    (Empty_set,Empty_set) -> Empty_set
	  | (Empty_set,d) -> d
	  | (d,Empty_set) -> d
	  | (d,e) -> Op_bin(d,And_b,e)
	end
    | Prop_call_par2 a -> get_res a
    | _ -> if is_res v then ocl_b v else Empty_set

(** ??? *)
and is_res v =
  let rec is_res_pnlist v =
    match v with
	Ocl.Name_lit a -> if a="res" then true else false
      | Tlist (a,b) -> (is_res_pnlist a) or (is_res_pnlist b)
      | Path (a,b) -> (is_res_pnlist a) or (is_res_pnlist b)
      | Nlist (a,b) -> (is_res_pnlist a) or (is_res_pnlist b)
      | _ -> false
  in
    match v with
	Inv1 (a,b) -> is_res b
      | Inv2 a -> is_res a
      | Inv3 (a,b) -> is_res a or is_res b
      | Log_exp2 (a,b,c) -> is_res b or is_res c
      | Rel_exp2 (a,b,c) -> is_res b or is_res c
      | Add_exp2 (a,b,c) -> is_res b or is_res c
      | Mult_exp2 (a,b,c) -> is_res b or is_res c
      | Unary_exp1 (a,b) -> is_res b
      | Postf_exp3 (a,b) -> is_res a or is_res b
      | Postf_exp4 (a,b) -> is_res a or is_res b
      | Prim_exp a -> is_res_pnlist a
      | If_exp (a,b,c) -> is_res a or is_res b or is_res c
      | Prop_call2 a -> is_res_pnlist a
      | Prop_call3 (a,b) -> is_res_pnlist a or is_res b
      | Prop_call4 (a,b) -> is_res_pnlist a or is_res b
      | Prop_call5 (a,b) -> is_res_pnlist a or is_res b
      | Prop_call6 (a,b) -> is_res_pnlist a or is_res b
      | Prop_call7 (a,b,c) -> is_res_pnlist a or is_res b or is_res c
      | Prop_call8 (a,b,c) -> is_res_pnlist a or is_res b or is_res c
      | Select a -> is_res a
      | Collect a -> is_res a
      | Reject a -> is_res a
      | Iterate a -> is_res a
      | Exists a -> is_res a
      | Forall a -> is_res a
      | Ocl.Intersection a -> is_res a
      | Union a -> is_res a
      | Difference a -> is_res a
      | Symmdiff a -> is_res a
      | Including a -> is_res a
      | Excluding a -> is_res a
      | Ocl.Includes a -> is_res a
      | Includes_all a -> is_res a
      | At a -> is_res a
      | Append a -> is_res a
      | Prepend a -> is_res a
      | Prop_call_par2 a -> is_res a
      | Prop_call_par3 (a,b) -> is_res a
      | Prop_call_par4 (a,b) -> is_res a or is_res b
      | Qualif a -> is_res a
      | Act_p_list1 (a,b) -> is_res a or is_res b
      | Decl1 (a,b) -> is_res_pnlist a
      | Decl3 (a,b,c,d) -> is_res_pnlist a or is_res_pnlist b or is_res d
      | Decl4 (a,e,b,c,d) -> is_res_pnlist a or is_res_pnlist b or is_res d
      | _ -> false

(** valeur d'une liste d'identificateurs
@return liste de chaînes de caractères correspondant aux noms de ces identificateurs *)
and devars w = 
    match w with 
	[] -> []
      | a::b -> (devar a)::(devars b)

(** teste si un objet appartient à une liste *)
and is_elem_of (a,b) = List.mem b a
(*
  match a with
      [] -> false
    | c::d -> if c=b then true else is_elem_of(d,b)
*)

(** ??? *)
and map_prop (u,v) = 
  let rec map_prop_pnlist (x,y) =
    match y with
	Ocl.Name_lit a ->
	  if is_elem_of(devars(get_vars x),List.hd(devars(get_vars(Prim_exp y))))
	  then Prim_exp y
	  else Postf_exp3(Prim_exp(Ocl.Name_lit(List.hd(devars(get_vars x)))),Prim_exp y)
      | _ -> Prim_exp y
  in
    match v with
	Log_exp2 (a,b,c) -> Log_exp2 (a,map_prop (u,b),map_prop (u,c))
      | Rel_exp2 (a,b,c) -> Rel_exp2 (a,map_prop (u,b),map_prop (u,c))
      | Add_exp2 (a,b,c) -> Add_exp2 (a,map_prop (u,b),map_prop (u,c))
      | Mult_exp2 (a,b,c) -> Mult_exp2 (a,map_prop (u,b),map_prop (u,c))
      | Unary_exp1 (a,b) -> Unary_exp1 (a,map_prop (u,b))
      | Prim_exp a -> map_prop_pnlist (u,a)
      | Postf_exp4 (a,b) -> Postf_exp4 (map_prop (u,a),map_prop (u,b))
      | If_exp (a,b,c) -> If_exp (map_prop (u,a),map_prop (u,b),map_prop (u,c))
      | Ocl.Intersection a -> Ocl.Intersection (map_prop (u,a))
      | Union a -> Union (map_prop (u,a))
      | Difference a -> Difference (map_prop (u,a))
      | Symmdiff a -> Symmdiff (map_prop (u,a))
      | Including a -> Including (map_prop (u,a))
      | Excluding a -> Excluding (map_prop (u,a))
      | Ocl.Includes a -> Ocl.Includes (map_prop (u,a))
      | Includes_all a -> Includes_all (map_prop (u,a))
      | At a -> At (map_prop (u,a))
      | Append a -> Append (map_prop (u,a))
      | Prepend a -> Prepend (map_prop (u,a))
      | Ocliskindof a -> Ocliskindof (map_prop (u,a))
      | Oclistypeof a -> Oclistypeof (map_prop (u,a))
      | Oclastype a -> Oclastype (map_prop (u,a))
      | Prop_call_par2 a -> Prop_call_par2 (map_prop (u,a))
      | Prop_call_par3 (a,b) -> Prop_call_par3 (map_prop (u,a),b)
      | Prop_call_par4 (a,b) -> Prop_call_par4 (map_prop (u,a),map_prop (u,b))
      | Qualif a -> Qualif (map_prop (u,a))
      | Act_p_list1 (a,b) -> Act_p_list1 (map_prop (u,a),map_prop (u,b))
      | _ -> v



(*** Traduction des attributs et des associations ***)

(** teste si un nom est lié à une classe du modèle UML
@param a le modèle UML (diagramme de classes)
@param b un nom d'attribut ou d'association (chaîne de caractères)
@param c un nom de classe *)
and is_property_of ((Model(name,x,y) as a),b,c) =
  let Uml_class(d,e,ee,f,g,h,i,j) = get_class(a,c) in
    match d with
	"" -> false
      | _ -> attr_name(find_attrib1(b,g))<>""
             or find_assoc(b,y)<>("",Multiplicity(Range("","")))

(** choisit la procédure de conversion à effectuer sur un concept UML,
suivant qu'il s'agit d'un attribut ou d'une association
@param a le modèle UML
@param b un nom d'attribut ou d'association
@param c un nom de classe *)
and get_type ((Model(name,x,y) as a),b,c) =
  let d,e = (* nom et attributs de la classe *)
    match get_class(a,c) with
	Uml_class(f,_,_,_,g,_,_,_) -> f,g
(*MG      | _-> failwith "get_type()" *)
  in
    match d with
	"" -> []
      | _ ->
	  let att,ass=find_attrib1(b,e),get_assoc(a,b) 
	  in
	    begin match attr_name(att) with
		"" -> 
		  begin match assoc_name(ass) with
		      "" -> []
		    | _ -> [ocl_b_assoc ass] (* conversion d'une association *)
		  end
	      | _ -> [ocl_b_attrib (att,d)]  (* conversion d'un attribut *)
	    end

(** traduction des associations UML en relations (ou fonctions) B
@return une relation, une fonction partielle ou une fonction totale
@return selon les multiplicités des rôles de l'association *)
and ocl_b_assoc (Association(a,b)) =
  let c_a,c_b,m_a,m_b =
    match b with
	((Role(_,_,c,Role_type d))::(Role(_,_,e,Role_type f))::q) -> d,f,c,e
      | _ -> "undef", "undef",Multiplicity(Range("","")),Multiplicity(Range("",""))
  in
  let u,x,y = 
    Type_base(Var2 a),
    Type_base(Var2(class_var(Type_lit c_a))),
    Type_base(Var2(class_var(Type_lit c_b)))
  in
    match m_a,m_b with
	Multiplicity(Range("0","1")),Multiplicity(Range("0","1")) ->
	  Exp_rel(u,Belong_b,Rel(x,Partial_inj,y))
      | Multiplicity(Range("0","1")),Multiplicity(Range("1","")) ->
	  Exp_rel(u,Belong_b,Rel(x,Partial_bij,y))
      | Multiplicity(Range("0","1")),Multiplicity(Range("0","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Partial_fun,y))
      | Multiplicity(Range("0","1")),Multiplicity(Range("1","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Partial_sur,y))

      |	Multiplicity(Range("1","")),Multiplicity(Range("0","1")) ->
	  Exp_rel(u,Belong_b,Rel(x,Injection,y))
      | Multiplicity(Range("1","")),Multiplicity(Range("1","")) ->
	  Exp_rel(u,Belong_b,Rel(x,Bijection,y))
      | Multiplicity(Range("1","")),Multiplicity(Range("0","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Function,y))
      | Multiplicity(Range("1","")),Multiplicity(Range("1","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Surjection,y))

      |	Multiplicity(Range("0","*")),Multiplicity(Range("0","1")) ->
	  Exp_rel(u,Belong_b,Rel(x,Partial_fun,y))
      | Multiplicity(Range("0","*")),Multiplicity(Range("1","")) ->
	  Exp_rel(u,Belong_b,Rel(x,Function,y))
      | Multiplicity(Range("0","*")),Multiplicity(Range("0","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Relation,y))
      | Multiplicity(Range("0","*")),Multiplicity(Range("1","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Relation,y))

      |	Multiplicity(Range("1","*")),Multiplicity(Range("0","1")) ->
	  Exp_rel(u,Belong_b,Rel(x,Partial_sur,y))
      | Multiplicity(Range("1","*")),Multiplicity(Range("1","")) ->
	  Exp_rel(u,Belong_b,Rel(x,Surjection,y))
      | Multiplicity(Range("1","*")),Multiplicity(Range("0","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Relation,y))
      | Multiplicity(Range("1","*")),Multiplicity(Range("1","*")) ->
	  Exp_rel(u,Belong_b,Rel(x,Relation,y))

      |	_ -> Exp_rel(u,Belong_b,Rel(x,Relation,y))

(** traduction des attributs de classes en relations (ou fonctions) B
@param v un attribut
@param w ???
@return une relation, une fonction partielle ou une fonction totale
@return suivant la multiplicité de l'attribut *)
and ocl_b_attrib (v,w) =
  let attribute_type t =
    match t with
	Str -> "String"
      | Char -> "Char"
      | Integer -> "Integer"
      | Real -> "Real"           (* ??? (rajouté) ??? *)
      | Boolean -> "Boolean"
      | Undefined -> "Undefined"
      | Att_type x -> x
    
  in let a_n,a_m,a_t,a_i =
    match v with
	Attribute(a,b,c,d) -> a,b,(attribute_type c),d
(*MG      | _ -> "undef",Multiplicity(Range("","")), "Undef", "" *)
  and a_c =
    match w with
	x -> x
  in
  let u,x,y = 
    Type_base(Var2 a_n),
    Type_base(Var2(class_var(Type_lit a_c))),
    Type_base(Var2(class_var(Type_lit a_t)))
  in
    match a_m with
	Multiplicity(Range("*","")) -> Exp_rel(u,Belong_b,Rel(x,Relation,y))
      | Multiplicity(Range("0","*")) -> Exp_rel(u,Belong_b,Rel(x,Relation,y))
      | Multiplicity(Range("0","1")) -> Exp_rel(u,Belong_b,Rel(x,Partial_fun,y))
      | Multiplicity(Range("1","")) -> Exp_rel(u,Belong_b,Rel(x,Function,y))
      | Multiplicity(Range("1","*")) -> Exp_rel(u,Belong_b,Rel(x,Relation,y))
      | _ -> Exp_rel(u,Belong_b,Rel(x,Relation,y))	



(*** Traduction des expressions de requêtes (OCL2B) ***)

(** conversion de l'expression de requête Select
(sélection du sous-ensemble d'éléments vérifiant un prédicat)
@return définition d'un ensemble en compréhension,
@return dans lequel le prédicat B est la conjonction
@return de prédicats de typage et du prédicat de filtrage *)
and ocl_b_select (u,v) =
  match u with
      Prop_call_par2 a ->
	ocl_b_select (Prop_call_par4(Prim_exp(Ocl.Name_lit (obj_n())),a),v)
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl1 (c,d) ->
	      Def_set ( get_vars a,
			Exp_rel (
			  Exp_rel(ocl_b_decl2 a,And_b,map_decl_prop(a,v)),
			  And_b,
			  ocl_b(map_prop(a,b)) ) )
	  | Prim_exp (c) ->
	      Def_set ( get_vars a,
			Exp_rel (
			  map_decl_prop (a,v),
			  And_b,
			  ocl_b(map_prop(a,b)) ) )
	  | _ -> failwith "select()"
	end
    | _ -> failwith "select()"

(** conversion de l'expression de requête Reject
(sélection du sous-ensemble d'éléments ne vérifiant pas un prédicat)
@return définition d'un ensemble en compréhension,
@return dans lequel le prédicat B est la conjonction
@return de prédicats de typage et de la négation du prédicat de filtrage *)
and ocl_b_reject (u,v) =
  match u with
      Prop_call_par2 a ->
	ocl_b_reject (Prop_call_par4(Prim_exp(Ocl.Name_lit (obj_n())),a),v)
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl1 (c,d) ->
	      Def_set ( get_vars a,
			Exp_rel (
			  Exp_rel(ocl_b_decl2 a,And_b,map_decl_prop(a,v)),
			  And_b,
			  Op_un(Not_b,ocl_b(map_prop(a,b))) ) )
	  | Prim_exp (c) ->
	      Def_set ( get_vars a,
			Exp_rel (
			  map_decl_prop(a,v),
			  And_b,
			  Op_un(Not_b,ocl_b(map_prop(a,b))) ) )
	  | _ -> failwith "reject()"
	end
    | _ -> failwith "reject()"

(** conversion de l'expression de requête Collect
(résultat de l'application d'une expression à tous les éléments de la collection source)
@return définition d'un ensemble en compréhension décrit à l'aide d'une union généralisée :
@return une expression OCL: source->collect(obj:Type | expression(obj)) sera traduite en B
@return par: union(obj).(obj:T[source] & T[expression(obj)]:Type | {T[expression(obj)]})
@return T étant le morphisme de transformation d'une expression OCL en une expression B *)
and ocl_b_collect1 (u,v) =
  match u with
      Prop_call_par2 a ->
	ocl_b_collect1 (Prop_call_par4(Prim_exp(Ocl.Name_lit (obj_n())),a),v)
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl1 (c,d) ->
	      Ran ( Def_set ( (get_vars a)@[Var "res"],
			      Exp_rel (
				ocl_b_decl2 a,
				And_b,
				Exp_rel (
				  map_decl_prop(a,v),
				  And_b,
				  Exp_rel (
				    Type_base(Var2 "res"),
				    Belong_b,
				    ocl_b(map_prop(a,b)) ) ) ) ) )
	  | Prim_exp (c) ->
	      Ran ( Def_set ( (get_vars a)@[Var "res"],
			      Exp_rel (
				map_decl_prop(a,v),
				And_b,
				Exp_rel (
				  Type_base(Var2 "res"),
				  Belong_b,
				  ocl_b(map_prop(a,b)) ) ) ) )
	  | _ -> failwith "collect()"
	end
    | _ -> failwith "collect()"

(** ??? conversion de l'expression de requête Collect (-> différence avec ocl_b_collect1 ?) ???
(résultat de l'application d'une expression à tous les éléments de la collection source)
@return définition d'un ensemble en compréhension décrit à l'aide d'une union généralisée :
@return une expression OCL: source->collect(obj:Type | expression(obj)) sera traduite en B
@return par: union(obj).(obj:T[source] & T[expression(obj)]:Type | {T[expression(obj)]})
@return T étant le morphisme de transformation d'une expression OCL en une expression B *)
and ocl_b_collect2 (u,v) =
  match u with
      Prop_call_par2 a ->
	ocl_b_collect2 (Prop_call_par4(Prim_exp(Ocl.Name_lit (obj_n())),a),v)
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl1 (c,d) ->
	      Union_q ( get_vars a,
			Exp_rel (
			  ocl_b_decl2 a,
			  And_b,
			  map_decl_prop(a,v) ),
			Ens(ocl_b(map_prop(a,b))) )
	  | Prim_exp (c) ->
	      Union_q ( get_vars a,
			map_decl_prop(a,v),
			Ens(ocl_b(map_prop(a,b))) )
	  | _ -> failwith "collect()"
	end
    | _ -> failwith "collect()"

(** conversion de l'expression de requête Iterate
(itération d'un calcul (avec accumulateur) sur tous les éléments de la collection)
@return Classe.allInstances()->iterate(cl:Classe; sum:Integer=0 | sum+cl.attribut)
@return est traduite en B par l'expression 0 + SIGMA(cl).(cl:classe | attribut(cl)) *)
and ocl_b_iterate (u,v) =
  let acc = function
      (Prim_exp(Number_lit x)) -> x
    | _ -> failwith "iterate.acc()"
  in
  match u with
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl4 (c,d,e,f,g) ->
	      begin match b with
		  Add_exp2(Plus,h,i) | Add_exp2(Minus,h,i) -> 
		    let new_b = (*MG factoriser le if then else *)
		      if h=Prim_exp(e) 
		      then i 
		      else h in
		    let b_exp = 
		      match b 
		      with 
			  Add_exp2(Minus,_,_) -> Unary_exp1(Minus_op,new_b) 
			| _ -> new_b in 
		    let sum_exp =
		      Sum_g( get_vars a,
			     Exp_rel(ocl_b_decl2 a,
				     And_b,map_decl_prop(a,v)),
			     ocl_b(map_prop(a,b_exp))) in
		    let acc (Prim_exp(Number_lit x)) = x in
		      if acc g<>"0" 
		      then Op_bin(ocl_b g,Plus_b,sum_exp) 
		      else sum_exp
		| Mult_exp2(Multiply,h,i) | Mult_exp2(Divide,h,i) -> 
		    let new_b = 
		      if h=Prim_exp(e) 
		      then i 
		      else h in
		    let b_exp = match b with 
			Mult_exp2(Divide,_,_)	-> Mult_exp2(Divide,Prim_exp(Number_lit "1"),new_b)
		      | _ -> new_b in 
		    let mult_exp =
		      Prod_g( get_vars a,
			      Exp_rel(ocl_b_decl2 a,
				      And_b,map_decl_prop(a,v)),
			      ocl_b(map_prop(a,b_exp))) in
		    let acc (Prim_exp(Number_lit x)) = x in
		      if acc g<>"1" 
		      then Op_bin(ocl_b g,Multiply_b,mult_exp) 
		      else mult_exp
		| _ -> failwith "iterate()"
	      end
	  | Decl3 (c,e,f,g) -> 
	      begin match b with
		  Add_exp2(Plus,h,i) | Add_exp2(Minus,h,i) -> 
		    let new_b = (*MG factoriser*) 
		      if h=Prim_exp(e) 
		      then i 
		      else h 
		    in
		    let b_exp = match b with 
			Add_exp2(Minus,_,_) -> Unary_exp1(Minus_op,new_b)
		      | _ ->  new_b
		    in 
		    let sum_exp = Sum_g ( get_vars a,
					  map_decl_prop(a,v),
					  ocl_b(map_prop(a,b_exp)) ) in
		      if acc g<>"0"
		      then Op_bin(ocl_b g,Plus_b,sum_exp)
		      else sum_exp
		| Mult_exp2(Multiply,h,i)
		| Mult_exp2(Divide,h,i) -> 
		    let new_b = if h=Prim_exp(e) then i else h in
		    let b_exp = match b with 
			Mult_exp2(Divide,_,_) -> 
			  Mult_exp2(Divide,Prim_exp(Number_lit "1"),new_b)
		      | _ -> new_b
		    in
		    let mult_exp = Prod_g ( get_vars a,
					    map_decl_prop(a,v),
					    ocl_b(map_prop(a,b_exp)) ) in
		      if acc g<>"1" 
		      then Op_bin(ocl_b g,Multiply_b,mult_exp) 
		      else mult_exp
		| _ -> failwith "iterate()"
	      end
	  | _ -> failwith "iterate()"
	end
    | _ -> failwith "iterate()" 

(** conversion de l'expression de requête ForAll
(expression vraie si tous les éléments de la collection vérifient un prédicat)
@return la quantification universelle s'exprime en B
@return par une expression de la forme !(x).(P_typage(x)=>P_filtrage(x))
@return où x est une liste d'identificateurs, P_typage et P_filtrage étant
@return des prédicats qui contraignent les variables de x *)
and ocl_b_forall (u,v) =
  match u with
      Prop_call_par2 a ->
	ocl_b_forall(Prop_call_par4(Prim_exp(Ocl.Name_lit (obj_n())),a),v)
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl1 (c,d) ->
	      Forall_b ( get_vars a,
			 Exp_rel (
			   ocl_b_decl2 a,
			   And_b,
			   map_decl_prop(a,v) ),
			 ocl_b(map_prop(a,b)) )
	  | Prim_exp (c) ->
	      Forall_b ( get_vars a, map_decl_prop(a,v), ocl_b(map_prop(a,b)) )
	  | _ -> failwith "forall()"
	end
    | _ -> failwith "forall()"

(** conversion de l'expression de requête Exists
(expression vraie si au moins un élément de la collection vérifie le prédicat)
@return la quantification existentielle s'exprime en B
@return par une expression de la forme #(x).(P_typage(x)=>P_filtrage(x))
@return où x est une liste d'identificateurs, P_typage et P_filtrage étant
@return des prédicats qui contraignent les variables de x *)
and ocl_b_exists (u,v) =
  match u with
      Prop_call_par2 a ->
	ocl_b_exists(Prop_call_par4(Prim_exp(Ocl.Name_lit (obj_n())),a),v)
    | Prop_call_par4 (a,b) ->
	begin match a with
	    Decl1 (c,d) ->
	      Exists_b ( get_vars a,
			 Exp_rel (
			   ocl_b_decl2 a,
			   And_b,
			   map_decl_prop(a,v) ),
			 ocl_b(map_prop(a,b)) )
	  | Prim_exp (c) ->
	      Exists_b ( get_vars a, map_decl_prop(a,v), ocl_b(map_prop(a,b)) )
	  | _ -> failwith "exists()"
	end
    | _ -> failwith "exists()"

	
(************ translation of a B-AST into a string **************)
(* À mettre dans un module utilitiaire genre "bstring" et donc
   let bstring.var b = ...
   let bstring.op = ...
*)
 	
let rec b_var_string b = 
  match b with
      Var2 u -> "Var2( "^u^" )"
    | Nat2 u -> "Nat2( "^u^" )"
	
and b_op_string = function
    (*MG
      Warning: this pattern-matching is not exhaustive.
      Here is an example of a value that is not matched:
    *)
      (Soustraction|Addition|Prepend_b|Append_b|At_b|Count_b|Composition|
      Produit_parallel|Produit_direct|Surcharge|CoAntirestriction|Antirestriction|
      Resdom|Closure|Produit_cartesien|Symmdiff_b|Is_empty_b) -> "?notdefined?"
  | Card_b -> "Card_b"
  | Intersection_b -> "Intersection_b"
  | Union_b -> "Union_b"
  | Difference_b -> "Difference_b"
  | First_b -> "First_b"
  | Last_b -> "Last_b"
  | Vide -> "Vide"
  | Equal_b -> "Equal_b"
  | Sup_b -> "Sup_b"
  | Low_b -> "Low_b"
  | Supequal_b -> "Supequal_b"
  | Lowequal_b -> "Lowequal_b"
  | Different_b -> "Different_b"
  | Multiply_b -> "Multiply_b"
  | Divide_b -> "Divide_b"
  | Plus_b -> "Plus_b"
  | Minus_b -> "Minus_b"
  | And_b -> "And_b"
  | Or_b -> "Or_b"
  | Implies_b -> "Implies_b"
  | Not_b -> "Not_b"
  | Belong_b -> "Belong_b"
  | Inclusion_b -> "Inclusion_b"
      
and b_exp_gauche b =
  match b with
      Ima (u,v) -> "Ima (Var("^devar u^") "^"Var("^devar v^") )"
    | Val u -> "Val ("^devar u^") "
	
and b_exp_string b =
  match b with
      Exp_rel(u,v,w) -> "Op_bin ("^b_exp_string u^b_op_string v^b_exp_string w^") "
    | Par_list a -> 	"Par_list ("^list_string (separateur (List.map (code_exp_droite) (a)) ",")^" )"
    | Ima2(u,v) -> "Ima2 ("^b_exp_string u^b_exp_string v^") "
    | Ima3(u,v) -> "Ima3 ("^b_exp_string u^b_exp_string v^") "
    | Type_base(u) -> "Type_base ("^b_var_string u^") "
    | Op_bin(u,v,w) -> "Op_bin ("^b_exp_string u^b_op_string v^b_exp_string w^") "
    | Op_un(u,v) -> "Op_un ("^b_op_string u^"("^b_exp_string v^")"^") "
    | Empty_set -> "{}"
    | If_exp_b(u,v,w) -> "If_exp ("^b_exp_string u^b_exp_string v^b_exp_string w^") "
    | Def_set(u,v) -> "Def_set (("^(list_string (separateur (List.map (devar) (u)) (" ")))^")"^b_exp_string v^") "
    | Union_q (a,b,c) -> "Union_q ("^list_string (separateur (List.map (devar) (a)) ",")^") "
	^" ) ( "^code_exp_droite b^" ) ( "^code_exp_droite c^" )"
    | Inter_q (a,b,c) -> "Inter_q ("^list_string (separateur (List.map (devar) (a)) ",")^") "
	^" ) ( "^code_exp_droite b^" ) ( "^code_exp_droite c^" )"
    | Sum_g (a,b,c) -> "Sum_g( "^list_string (separateur (List.map (devar) (a)) ",")^") "
	^" ) ( "^code_exp_droite b^" ) ( "^code_exp_droite c^" )"
    | Prod_g (a,b,c)  -> "Prod_g ("^list_string (separateur (List.map (devar) (a)) ",")^") "
	^" ) ( "^code_exp_droite b^" ) ( "^code_exp_droite c^" )"
    | Forall_b(a,b,c)->"Forall_b ("^list_string (separateur (List.map (devar) (a)) ",")^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Exists_b(a,b,c)->"Exists_b ("^list_string (separateur (List.map (devar) (a)) ",")^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"    
    | _ -> "UNDEF_TYPE"

and b_relation_string b =
  match b with
      Inclut->"Inclut"
(*MG | Inclusion -> "Inclus" *)
    | Inclut_ou_egale->"Inclus_ou_egale" (*MG orthographe ?? *)
    | Appartient->"Appartient"
    | Different->"Different"
    | Egale->"Egale"
    | Est_def->"Est_def"
    | Inferieure->"Inferieure"
    | No_appart->"No_appart"

and b_pred_string b =
  match b with
      Predicat u -> 
	"Predicat ("^b_exp_string u^") "
    | Predicat1 (u,v,w) -> 
	"Predicat1 ("^b_exp_string u^b_relation_string v^b_exp_string w^") "
    | Qlq (u,v,w) -> 
	"Quelquesoit ("^list_string (separateur (List.map (devar) (u)) ",")^b_pred_string v^b_pred_string w^") "
    | EXT (u,v,w) -> 
	"Exists ("^list_string (separateur (List.map (devar) (u)) ",")^b_pred_string v^b_pred_string w^") "
    | AND (u,v) -> 
	"AND ("^b_pred_string u^b_pred_string v^") "
    | _ -> failwith "b_pred_string()"

and b_def_string b =
  match b with
      Definition1 (u,v) -> (b_exp_gauche u)^(b_exp_string v)
    | Definition2 u -> b_pred_string u

and b_oper_string (Oper (c,d,e,Pre f,g)) =
  let u = match c with 
      [] -> "\n\tListe()"
    | _ -> "\n\tListe ("^(list_string (separateur (List.map (fun x -> "(Var "^x^")") (List.map devar c)) " "))^" )"
  and v = match e with
      [] -> "\n\tListe()"
    | _ -> "\n\t	Liste ("^(list_string(separateur (List.map (fun x -> "(Var "^x^")") (List.map devar e)) " "))^" )"
  and w = match f with
      [] -> "\n\tPre()"
      | _ -> "\n\tPre ("^(list_string (separateur (List.map b_pred_string (f)) " "))^" )"
  and x = "Sub" (* b_sub_string g *)
  in 
    "\n\tOper ("^u^"Var("^(devar d)^")"^v^w^x^" )"
    
and b_const_string b =
  match b with
      Mache(a,Sets c,Uses d,Extendes e,Includes f, Promote g, Definition  h, Variables(i),Invariant(j),Initialisation(k),Operation(l)) -> 
	"Machine (\n\t"^
	"Var ("^devar a^")\n"^
(*	"Sets ("^(list_string (separateur (List.map (devar) (c)) (" ")))^")\n\t"^ *)
        "SETS" ^ "\n" ^ entree( separateur (List.map codage_sets c) " ^") ^ "\n" ^
	"Uses ("^(list_string (separateur (List.map (devar) (d)) (" ")))^")\n\t"^
	"Extends ("^(list_string (separateur (List.map (devar) (e)) (" ")))^")\n\t"^
	"Includes ("^(list_string (separateur (List.map (devar) (f)) (" ")))^")\n\t"^
	"Promote ("^(list_string (separateur (List.map (devar) (g)) (" ")))^")\n\t"^
	"Definition ("^(list_string (separateur (List.map (b_def_string) (h)) (" ")))^")\n\t"^
	"Variables ("^(list_string (separateur (List.map (devar) (i)) (" ")))^")\n\t"^
	"Invariant ("^(list_string (separateur (List.map (b_pred_string) (j)) (" ")))^")\n\t"^
	"Initialisation ("        ^")\n\t"^
	"Operations ("^(list_string (separateur (List.map (b_oper_string) (l)) (" ")))^")\n         )"
	

(************ translation of B-AST into B concrete syntax **************)

let rec b_abs_conc b =
  match b with
      Exp_rel _ | Ran _ | Inv _ | Dom _ | Rel _ | Tuple _ | Ens _ | Type_base _ | Ima2 _ | Ima3 _ | Op_bin _ | Op_un _ | If_exp_b _ | Def_set _ |  Union_q _ | Inter_q _ | Sum_g _ | Prod_g _ | Forall_b _ | Exists_b _
	-> code_exp_droite b
    | _ -> failwith "b_abs_conc()"

and b_abs_constraint b =
  match b with
      Mache _ -> string_machine b  
    | _ -> failwith "b_abs_constraint()"

;;
