(*** $Id$ ***)



(** {5 Décompilateur d'expressions B }
@author 
@version 
*)



open B





(*** Fonctions auxiliaires ***)

(** ajout d'un séparateur entre les éléments d'une liste
@param k une liste de chaînes de caractères
@param t le séparateur à introduire
@return [ separateur ["a";"b"] "/" = ["a/";"b"] ] *)
let rec separateur k t =
  match k with
      u::(h::g as v) -> (u^" "^t)::(separateur v t)
    | _ -> k
;;

(** concaténation d'une liste de chaînes de caractères *)
let rec list_string l = List.fold_right (^) l ""
(*
  match l with
      []-> ""
    | u::v -> u^(list_string v)
*)
;;

(* on pourrait remplacer: fun liste sep -> list_string(separateur liste sep) par: *)
(*
let sep_liste liste sep =
  match liste with
    | [] -> ""
    | h::t -> List.fold_left (fun x y -> x^" "^sep^y) h t
;;
*)

(** écriture d'une liste de chaînes de caractères sous un certain format
@return [ entree ["a";"b"] = "\ta\n\tb\n" ], avec les notations :
        "\t" = tabulation et "\n" = saut de ligne *)
let rec entree h = List.fold_right (fun u v -> "\t"^u^"\n"^v) h ""
(*
  match h with
      [] -> ""
    | u::v- > "\t"^u^"\n"^(entree v)
*)
;;

(* on pourrait remplacer: fun liste sep -> entree(separateur liste sep) par: *)
(*
let rec entree_liste liste sep =
  match liste with
    | [] -> ""
    | [x] -> "\t"^x^"\n"
    | u::(h::g as v) -> "\t"^u^" "^sep^"\n"^(entree_liste v sep)
;;
*)





(*** PASSAGE DE LA SYNTAXE ABSTRAITE A LA SYNTAXE CONCRETE B ***)

(** passage de la syntaxe abstraite à la syntaxe concrète des types *)
let rec code_type u =
  match u  with
      String -> "STRING"
    | Nat -> "NAT"
    | Nat1 -> "NAT1"
    | Entier -> "Z"
    | Var2 v -> v
    | Nat2 v -> v
    | SEQ(v) -> "seq("^(code_type v)^")" 
    | SEQ1(v) -> "seq1("^(code_type v)^")" 
    | POW(v) -> "POW("^(code_type v)^")"
    | POW1(v) -> "POW1("^(code_type v)^")"
    | Bool -> "BOOL"
;;

(** codage des relations (fonctions) *)
let code_fonct u =
  match u with
      Function -> "-->"          
    | Partial_fun -> "+->"
    | Relation -> "<->"
    | Partial_inj -> ">+>"
    | Partial_bij -> ">+>>"
    | Bijection -> ">->>"
    | Injection -> ">->"
    | Surjection -> "-->>"
    | Partial_sur -> "+->>"
;;
          
(** codage des expressions gauches *)
let code_exp_gauche u =
  match u with
      Ima(a,b)-> (devar a)^"("^(devar b)^")"
    | Val a->devar(a)
;;

(** codage des opérateurs *)
let code_oper = function
    Closure -> "closure"
  | Card -> "card"
  | Intersection -> "/\\"
  | Union -> "\\/"
  | Difference -> "-"
  | First -> "first"
  | Last -> "tail"
  | Vide -> "{}"
  | Equal -> "="
  | Sup -> ">"
  | Low -> "<"
  | Supequal -> ">="
  | Lowequal -> "<="
  | Different -> "/="
  | Multiply -> "*"
  | Divide -> "/"
  | Plus -> "+"
  | Minus -> "-"
  | And -> " & "
  | Or -> " or "
  | Implies -> " => "
  | Not -> "not"
  | Belong -> ":"
  | Inclusion -> "<:"
  | Addition -> "\\/"
  | Resdom -> "<|"
  | Produit_cartesien -> "*"
  | Antirestriction -> "<<|"
  | Soustraction -> "-"
  | CoAntirestriction -> "|>>"
  | Produit_parallel -> "||"
  | Produit_direct -> "><"
  | Composition -> ";"
  | Surcharge -> "<+"
  | _ -> ""
;;

(** codage des expressions droites *)
let rec code_exp_droite u =
  match u with
      Exp_rel (a,b,c)->
	let v = (code_exp_droite a)^(code_oper b)^(code_exp_droite c) in
	  begin
	    match b with
		Composition | Resdom -> "("^v^")"
	      | _ -> v
	  end
    | Par_list a -> list_string (separateur (List.map code_exp_droite a) ",")
    | Ran a -> "ran("^(code_exp_droite a)^")"
    | Type_base a -> code_type a
    | Val_av a -> (code_exp_droite a)^"$0"
    | Dom a -> "dom("^(code_exp_droite a)^")"
    | Inv a -> "("^(code_exp_droite a)^")~" 
    | Ens a ->"{"^(code_exp_droite a)^"}"
    | Rel(a,b,c) -> "("^(code_exp_droite a)^(code_fonct b)^(code_exp_droite c)^")"
    | Tuple(a,b) -> (code_exp_droite a)^"|->"^(code_exp_droite b)
    | Ima2(a,b) -> (code_exp_droite a)^"("^(code_exp_droite b)^")"
    | Ima3(a,b) -> (code_exp_droite a)^"["^(code_exp_droite b)^"]"
    | Op_bin(a,b,c) -> (code_exp_droite a)^(code_oper b)^(code_exp_droite c)
    | Op_un(a,b) -> (code_oper a)^"("^(code_exp_droite b)^")"
    | Empty_set -> "{}"
    | If_exp (a,b,c) ->
	"IF "^(code_exp_droite a)^" THEN\n"^(code_exp_droite b)^"\n"
	^"ELSE\n"^(code_exp_droite c)^"\n"
    | Def_set(a,b) ->
	"{"^(list_string (separateur (List.map devar a) ","))
	^" | "^(code_exp_droite b)^" }"
    | Union_q (a,b,c) ->
	"UNION("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_exp_droite b)^" | "^(code_exp_droite c)^" )"
    | Inter_q (a,b,c) ->
	"INTER("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_exp_droite b)^" | "^(code_exp_droite c)^" )"
    | Sum_g (a,b,c) ->
	"SIGMA("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_exp_droite b)^" | "^(code_exp_droite c)^" )"
    | Prod_g (a,b,c)  ->
	"PI("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_exp_droite b)^" | "^(code_exp_droite c)^" )"
    | Forall(a,b,c) ->
	"!("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_exp_droite b)^"=>"^(code_exp_droite c)^")"
    | Exists(a,b,c) ->
	"#("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_exp_droite b)^" & "^(code_exp_droite c)^")"
 (* | _ -> failwith "code_exp_droite()" *)
;;

(** codage des opérateurs utilisés dans la syntaxe des prédicats *)
let code_relation u =
  match u with
      Inclus -> "<<:"
    | Inclus_ou_egal -> "<:"
    | Appartient -> ":"
    | Different_rel -> "/="
    | Egal -> "="
    | Est_def -> "=="
    | Inferieur -> "<"
    | No_appart -> "/:"
    | _ -> ""
;;

(** codage des prédicats *)
let rec code_pred u =
  match u with
      Predicat v -> code_exp_droite v
    | Predicat1 (v,r,t) -> (code_exp_droite v)^(code_relation r)^(code_exp_droite t)
    | Predicat2 (v,u,t,x,p) ->
	(code_exp_droite v)^(code_relation u)^(code_exp_droite t)
	^(code_fonct x)^(code_exp_droite p)
    | Predicat3(a,b) -> (code_exp_droite a)^"("^(code_exp_droite b)^")"
    | Predicat4 s -> s
    | Qlq(a,b,c) ->
	"!("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_pred b)^"=>"^(code_pred c)^")"
    | EXT(a,b,c) ->
	"#("^(list_string (separateur (List.map devar a) ","))
	^").("^(code_pred b)^" & "^(code_pred c)^")"
    | AND (a,b) -> "("^(code_pred a)^" & "^(code_pred b)^")"
    | OR (a,b) -> "("^(code_pred a)^" or "^(code_pred b)^")"
;;

(** codage des définitions *)
let rec codage_def e =
  match e with
      [] ->[]
    | (Definition1 (a,c))::v ->
	((code_exp_gauche a)^"=="^(code_exp_droite c))::(codage_def v)
    | (Definition2 a)::v -> (code_pred a)::(codage_def v)
;;

(** codage des substitutions *)
let rec string_Sub d =
  match d with
      Sub(a,b) -> "\t"^((code_exp_gauche a)^":="^(code_exp_droite b))
    | Subst(a,b) -> "\t"^((code_exp_droite a)^":="^(code_exp_droite b))
    | Dev_tq(a,b) -> 
	"\t"^(list_string (separateur (List.map devar a) ","))^
	" :( "^(code_exp_droite b)^" )"
    | If(a,b,c) ->
        "\tIF "^(code_pred a)^"\n"^"\tTHEN\n"^(string_Sub b)^"\n"^
        "\tELSE\n"^(string_Sub c)^"\tEND\n"
    | Any(a,b,c) ->
        "\tANY "^(list_string (separateur (List.map devar a) ","))^ 
        " WHERE\n"^(entree (separateur(List.map code_pred b) "&"))^ 
        "\n\tTHEN\n"^(string_Sub c)^"\n\tEND\n"
    | SELECT((a,b),c) ->
	let rec trt_branche_select s =
	  begin
	    match s with
		[] -> ""
	      | (x,v)::w ->
		  if x=[] then "\tELSE\n\t"^(string_Sub v)^"\tEND"
		  else "\tWHEN  "^(code_pred (List.hd x))^
                       "THEN"^(string_Sub v)^(trt_branche_select w)^"\n\tEND\n"
	  end
	in "\tSELECT "^(code_pred a)^
           "\n\tTHEN\n"^(string_Sub b)^"\n"^(trt_branche_select c)
    | SKIP -> "\tskip\n"
    | Appel1(a,b) ->
	"\t"^(devar a)^"("^(list_string(separateur (List.map devar b) ","))^")"
    | Parallel a ->
	begin
          match a with
              [] -> ""
            | x::y ->
		begin
		  match y with
		      [] -> (* "\t"^ *) string_Sub x 
		    | _ -> (* "\t"^ *)
                           (string_Sub x)^"  ||"^"\n"^(string_Sub (Parallel y))
		end
	end
;;

(** codage d'une opération *)
let string_oper (Oper(r, e, a, Pre c, d)) =
  let u =
    match r with
	[] -> ""
      | _ -> (list_string(separateur (List.map devar r) ","))^"<--"
  and v =
    match a with
	[] -> "=\n"
      | _ -> "("^(list_string(separateur (List.map devar a) ","))^")="^"\n"
  and w =
    match c with
	[] -> "BEGIN"
      | _ -> "PRE\n"^(entree (separateur (List.map code_pred c) "&"))^"THEN"
  and x = "\n"^(string_Sub d)^"\nEND"
  in u^(devar e)^v^w^x
;;

(** application du codage d'une opération à une liste d'opérations *)
let rec string_liste_oper l =
  match l with
      [] -> ""
    | [x] -> string_oper x
    | u::v -> (string_oper u)^" ;"^"\n\n"^(string_liste_oper v)
;;

(** codage des ensembles *)
let codage_sets e =
  match e with
    | Set1 a -> devar a
    | Set2 a -> code_exp_droite a
;;

(** codage des différentes clauses *)
let string_clauses(Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
		   Variables f, Invariant g, Initialisation h, Operations i) =
  let v1 =
    match b with
	[] -> ""
      | _ -> "SETS\n"^(entree(separateur (List.map codage_sets b) " ^"))^"\n"
  and v2 =
    match c with
	[] -> ""
      | _ -> "\nUSES\n"^(entree(separateur (List.map devar c) ","))^"\n"
  and v3 =
    match c1 with
	[] -> ""
      | _ -> "EXTENDS\n"^(entree(separateur (List.map devar c1) ","))^"\n"
  and v4 =
    match d with
	[] -> ""
      | _ -> "INCLUDES\n"^(entree(separateur (List.map devar d) ","))^"\n"
  and v5 =
    match j with
	[] -> ""
      | _ -> "PROMOTES\n"^(entree(separateur (List.map devar j) ","))^"\n"    
  and v6 =
    match e with
	[] -> ""
      | _ -> "DEFINITIONS\n"^(entree(separateur (codage_def e) " ^"))^"\n"
  and v7 =
    match f with
	[] -> ""
      | _ -> "VARIABLES\n"^(entree(separateur (List.map devar f) ","))^"\n"
  and v8 =
    match g with
	[] -> ""
      | _ -> "INVARIANT\n"^(entree(separateur (List.map code_pred g) "&"))^"\n"
  and v9 =
    match h with
	Parallel [] -> ""
      | _ -> "INITIALISATION\n"^(string_Sub h)
  and v10 =
    match i with
	[] -> ""
      | _ -> "\nOPERATIONS\n"^(string_liste_oper i)^"\n"
  in
    v1^v2^v3^v4^v5^v6^v7^v8^v9^v10^"\nEND\n"   

(** codage d'une machine *)
let rec string_machine u =
  match u with
      Machine(a, Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
	    Variables f, Invariant g, Initialisation h, Operations i) ->
	"\nMACHINE "^(devar a)^"\n"^
	(string_clauses (Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
			 Variables f, Invariant g, Initialisation h, Operations i))

    | Refinement(a, a1, Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
		 Variables f, Invariant g, Initialisation h, Operations i) ->
	"\nREFINEMENT "^(devar a)^"\nREFINES "^(devar a1)^"\n"^
	(string_clauses (Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
			 Variables f, Invariant g, Initialisation h, Operations i))
    | _ -> failwith "string_machine()"





(*** TRADUCTION DE L'ARBRE B EN UNE CHAINE DE CARACTERES ***)

(** ??? écriture des ensembles de base (-> incomplet ?) ??? *)	
let rec b_var_string b = 
  match b with
      Var2 u -> "Var2( "^u^" )"
    | Nat2 u -> "Nat2( "^u^" )"
    | _ -> failwith "b_var_string()"

(** ??? écriture des opérateurs (-> incomplet ?) ??? *)	
and b_op_string = function
    Card -> "Card"
  | Intersection -> "Intersection"
  | Union -> "Union"
  | Difference -> "Difference"
  | First -> "First"
  | Last -> "Last"
  | Vide -> "Vide"
  | Equal -> "Equal"
  | Sup -> "Sup"
  | Low -> "Low"
  | Supequal -> "Supequal"
  | Lowequal -> "Lowequal"
  | Different -> "Different"
  | Multiply -> "Multiply"
  | Divide -> "Divide"
  | Plus -> "Plus"
  | Minus -> "Minus"
  | And -> "And"
  | Or -> "Or"
  | Implies -> "Implies"
  | Not -> "Not"
  | Belong -> "Belong"
  | Inclusion -> "Inclusion"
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
    | If_exp(u,v,w) -> "If_exp ("^(b_exp_string u)^(b_exp_string v)^(b_exp_string w)^") "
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
    | Forall(a,b,c) ->
	"Forall ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"
    | Exists(a,b,c) ->
	"Exists ("^(list_string (separateur (List.map devar a) ","))^") "
	^" ) ( "^(code_exp_droite b)^" ) ( "^(code_exp_droite c)^" )"    
    | _ -> "UNDEF_TYPE"

(** écriture des opérateurs utilisés dans la syntaxe des prédicats *)
and b_relation_string b =
  match b with
      Inclus -> "Inclus"
    | Inclus_ou_egal -> "Inclus_ou_egal"
    | Appartient -> "Appartient"
    | Different_rel -> "Different_rel"
    | Est_def -> "Est_def"
    | Egal -> "Egal"
    | Inferieur -> "Inferieur"
    | No_appart -> "No_appart"
    | Intersection_rel -> "Intersection_rel"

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
      Machine(a, Sets c, Uses d, Extends e, Includes f, Promotes g, Definitions h,
	    Variables i, Invariant j, Initialisation k, Operations l) ->
	"Machine (\n\t"^
	"Var ("^(devar a)^")\n"^
(*
	"Sets ("^(list_string (separateur (List.map devar c) " "))^")\n\t"^
*)
        "SETS\n"^(entree (separateur (List.map codage_sets c) " ^"))^"\n"^
	"Uses ("^(list_string (separateur (List.map devar d) " "))^")\n\t"^
	"Extends ("^(list_string (separateur (List.map devar e) " "))^")\n\t"^
	"Includes ("^(list_string (separateur (List.map devar f) " "))^")\n\t"^
	"Promotes ("^(list_string (separateur (List.map devar g) " "))^")\n\t"^
	"Definitions ("^(list_string (separateur (List.map b_def_string h) " "))^")\n\t"^
	"Variables ("^(list_string (separateur (List.map devar i) " "))^")\n\t"^
	"Invariant ("^(list_string (separateur (List.map b_pred_string j) " "))^")\n\t"^
	"Initialisation (" (* ??? *) ^")\n\t"^
	"Operations ("^(list_string (separateur (List.map b_oper_string l) " "))^")\n         )"
    | _ -> failwith "b_const_string()"
	
