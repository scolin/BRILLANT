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
(** écriture d'une liste de chaînes de caractères,
le séparateur d'éléments étant donné *)
let lsep_str liste sep =
  match liste with
    | [] -> ""
    | h::t -> List.fold_left (fun x y -> x^" "^sep^y) h t
;;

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
let fonct u =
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
let exp_gauche u =
  match u with
      Ima(a,b)-> (devar a)^"("^(devar b)^")"
    | Val a->devar(a)
;;

(** codage des opérateurs *)
let code_op = function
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
let rec exp_droite u =
  match u with
      Exp_rel (a,b,c)->
	let v = (exp_droite a)^(code_op b)^(exp_droite c) in
	  begin
	    match b with
		Composition | Resdom -> "("^v^")"
	      | _ -> v
	  end
    | Par_list a -> lsep_str (List.map exp_droite a) ","
    | Ran a -> "ran("^(exp_droite a)^")"
    | Type_base a -> code_type a
    | Val_av a -> (exp_droite a)^"$0"
    | Dom a -> "dom("^(exp_droite a)^")"
    | Inv a -> "("^(exp_droite a)^")~" 
    | Ens a ->"{"^(exp_droite a)^"}"
    | Rel(a,b,c) -> "("^(exp_droite a)^(fonct b)^(exp_droite c)^")"
    | Tuple(a,b) -> (exp_droite a)^"|->"^(exp_droite b)
    | Ima2(a,b) -> (exp_droite a)^"("^(exp_droite b)^")"
    | Ima3(a,b) -> (exp_droite a)^"["^(exp_droite b)^"]"
    | Op_bin(a,b,c) -> (exp_droite a)^(code_op b)^(exp_droite c)
    | Op_un(a,b) -> (code_op a)^"("^(exp_droite b)^")"
    | Empty_set -> "{}"
    | If_exp (a,b,c) ->
	"IF "^(exp_droite a)^" THEN\n"^(exp_droite b)^"\n"
	^"ELSE\n"^(exp_droite c)^"\n"
    | Def_set(a,b) ->
	"{"^(lsep_str (List.map devar a) ",")
	^" | "^(exp_droite b)^" }"
    | Union_q (a,b,c) ->
	"UNION("^(lsep_str (List.map devar a) ",")
	^").("^(exp_droite b)^" | "^(exp_droite c)^" )"
    | Inter_q (a,b,c) ->
	"INTER("^(lsep_str (List.map devar a) ",")
	^").("^(exp_droite b)^" | "^(exp_droite c)^" )"
    | Sum_g (a,b,c) ->
	"SIGMA("^(lsep_str (List.map devar a) ",")
	^").("^(exp_droite b)^" | "^(exp_droite c)^" )"
    | Prod_g (a,b,c)  ->
	"PI("^(lsep_str (List.map devar a) ",")
	^").("^(exp_droite b)^" | "^(exp_droite c)^" )"
    | Forall(a,b,c) ->
	"!("^(lsep_str (List.map devar a) ",")
	^").("^(exp_droite b)^"=>"^(exp_droite c)^")"
    | Exists(a,b,c) ->
	"#("^(lsep_str (List.map devar a) ",")
	^").("^(exp_droite b)^" & "^(exp_droite c)^")"
 (* | _ -> failwith "exp_droite()" *)
;;

(** codage des opérateurs utilisés dans la syntaxe des prédicats *)
let relation u =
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
let rec pred u =
  match u with
      Predicat v -> exp_droite v
    | Predicat1 (v,r,t) -> (exp_droite v)^(relation r)^(exp_droite t)
    | Predicat2 (v,u,t,x,p) ->
	(exp_droite v)^(relation u)^(exp_droite t)
	^(fonct x)^(exp_droite p)
    | Predicat3(a,b) -> (exp_droite a)^"("^(exp_droite b)^")"
    | Predicat4 s -> s
    | Qlq(a,b,c) ->
	"!("^(lsep_str (List.map devar a) ",")
	^").("^(pred b)^"=>"^(pred c)^")"
    | EXT(a,b,c) ->
	"#("^(lsep_str (List.map devar a) ",")
	^").("^(pred b)^" & "^(pred c)^")"
    | AND (a,b) -> "("^(pred a)^" & "^(pred b)^")"
    | OR (a,b) -> "("^(pred a)^" or "^(pred b)^")"
;;

(** codage des définitions *)
let rec code_def e =
  match e with
      [] ->[]
    | (Definition1 (a,c))::v ->
	((exp_gauche a)^"=="^(exp_droite c))::(code_def v)
    | (Definition2 a)::v -> (pred a)::(code_def v)
;;

(** codage des substitutions *)
let rec sub d =
  match d with
      Sub(a,b) -> "\t"^((exp_gauche a)^":="^(exp_droite b))
    | Subst(a,b) -> "\t"^((exp_droite a)^":="^(exp_droite b))
    | Dev_tq(a,b) -> 
	"\t"^(lsep_str (List.map devar a) ",")^
	" :( "^(exp_droite b)^" )"
    | If(a,b,c) ->
        "\tIF "^(pred a)^"\n"^"\tTHEN\n"^(sub b)^"\n"^
        "\tELSE\n"^(sub c)^"\tEND\n"
    | Any(a,b,c) ->
        "\tANY "^(lsep_str (List.map devar a) ",")^ 
        " WHERE\n"^(entree (separateur(List.map pred b) "&"))^ 
        "\n\tTHEN\n"^(sub c)^"\n\tEND\n"
    | SELECT((a,b),c) ->
	let rec trt_branche_select s =
	  begin
	    match s with
		[] -> ""
	      | (x,v)::w ->
		  if x=[] then "\tELSE\n\t"^(sub v)^"\tEND"
		  else "\tWHEN  "^(pred (List.hd x))^
                       "THEN"^(sub v)^(trt_branche_select w)^"\n\tEND\n"
	  end
	in "\tSELECT "^(pred a)^
           "\n\tTHEN\n"^(sub b)^"\n"^(trt_branche_select c)
    | SKIP -> "\tskip\n"
    | Appel1(a,b) ->
	"\t"^(devar a)^"("^(lsep_str (List.map devar b) ",")^")"
    | Parallel a ->
	begin
          match a with
              [] -> ""
            | x::y ->
		begin
		  match y with
		      [] -> (* "\t"^ *) sub x 
		    | _ -> (* "\t"^ *)
                           (sub x)^"  ||"^"\n"^(sub (Parallel y))
		end
	end
;;

(** codage d'une opération *)
let oper (Oper(r, e, a, Pre c, d)) =
  let u =
    match r with
	[] -> ""
      | _ -> (lsep_str (List.map devar r) ",")^"<--"
  and v =
    match a with
	[] -> "=\n"
      | _ -> "("^(lsep_str (List.map devar a) ",")^")="^"\n"
  and w =
    match c with
	[] -> "BEGIN"
      | _ -> "PRE\n"^(entree (separateur (List.map pred c) "&"))^"THEN"
  and x = "\n"^(sub d)^"\nEND"
  in u^(devar e)^v^w^x
;;

(** application du codage d'une opération à une liste d'opérations *)
let rec liste_oper l =
  match l with
      [] -> ""
    | [x] -> oper x
    | u::v -> (oper u)^" ;"^"\n\n"^(liste_oper v)
;;

(** codage des ensembles *)
let code_sets e =
  match e with
    | Set1 a -> devar a
    | Set2 a -> exp_droite a
;;

(** codage des différentes clauses *)
let clauses(Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
		   Variables f, Invariant g, Initialisation h, Operations i) =
  let v1 =
    match b with
	[] -> ""
      | _ -> "SETS\n"^(entree(separateur (List.map code_sets b) " ^"))^"\n"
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
      | _ -> "DEFINITIONS\n"^(entree(separateur (code_def e) " ^"))^"\n"
  and v7 =
    match f with
	[] -> ""
      | _ -> "VARIABLES\n"^(entree(separateur (List.map devar f) ","))^"\n"
  and v8 =
    match g with
	[] -> ""
      | _ -> "INVARIANT\n"^(entree(separateur (List.map pred g) "&"))^"\n"
  and v9 =
    match h with
	Parallel [] -> ""
      | _ -> "INITIALISATION\n"^(sub h)
  and v10 =
    match i with
	[] -> ""
      | _ -> "\nOPERATIONS\n"^(liste_oper i)^"\n"
  in
    v1^v2^v3^v4^v5^v6^v7^v8^v9^v10^"\nEND\n"   

(** codage d'une machine *)
let rec machine u =
  match u with
      Machine(a, Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
	    Variables f, Invariant g, Initialisation h, Operations i) ->
	"\nMACHINE "^(devar a)^"\n"^
	(clauses (Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
			 Variables f, Invariant g, Initialisation h, Operations i))

    | Refinement(a, a1, Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
		 Variables f, Invariant g, Initialisation h, Operations i) ->
	"\nREFINEMENT "^(devar a)^"\nREFINES "^(devar a1)^"\n"^
	(clauses (Sets b, Uses c, Extends c1, Includes d, Promotes j, Definitions e,
			 Variables f, Invariant g, Initialisation h, Operations i))
    | _ -> failwith "machine()"





(*** TRADUCTION DE L'ARBRE B EN UNE CHAINE DE CARACTERES ***)

(** ??? écriture des ensembles de base (-> incomplet ?) ??? *)	
let rec var_str b = 
  match b with
      Var2 u -> "Var2( "^u^" )"
    | Nat2 u -> "Nat2( "^u^" )"
    | _ -> failwith "var_str()"

(** ??? écriture des opérateurs (-> incomplet ?) ??? *)	
and op_str = function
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
  | _ -> failwith "op_str()"

(** écriture des expressions gauches *)
and exp_gauche_str b =
  match b with
      Ima (u,v) -> "Ima (Var("^(devar u)^") "^"Var("^(devar v)^") )"
    | Val u -> "Val ("^(devar u)^") "

(** écriture des expressions droites susceptibles de résulter de
la traduction d'une expression OCL en une expression B *)
and exp_str b =
  match b with
      Exp_rel(u,v,w) -> "Op_bin ("^(exp_str u)^(op_str v)^(exp_str w)^") "
    | Par_list a -> "Par_list ("
                    ^(lsep_str (List.map exp_droite a) ",")^" )"
    | Ima2(u,v) -> "Ima2 ("^(exp_str u)^(exp_str v)^") "
    | Ima3(u,v) -> "Ima3 ("^(exp_str u)^(exp_str v)^") "
    | Type_base(u) -> "Type_base ("^(var_str u)^") "
    | Op_bin(u,v,w) -> "Op_bin ("^(exp_str u)^(op_str v)^(exp_str w)^") "
    | Op_un(u,v) -> "Op_un ("^(op_str u)^"("^(exp_str v)^")"^") "
    | Empty_set -> "{}"
    | If_exp(u,v,w) -> "If_exp ("^(exp_str u)^(exp_str v)^(exp_str w)^") "
    | Def_set(u,v) ->
	"Def_set (("^(lsep_str (List.map devar u) " ")
	^")"^(exp_str v)^") "
    | Union_q (a,b,c) ->
	"Union_q ("^(lsep_str (List.map devar a) ",")^") "
	^" ) ( "^(exp_droite b)^" ) ( "^(exp_droite c)^" )"
    | Inter_q (a,b,c) ->
	"Inter_q ("^(lsep_str (List.map devar a) ",")^") "
	^" ) ( "^(exp_droite b)^" ) ( "^(exp_droite c)^" )"
    | Sum_g (a,b,c) ->
	"Sum_g( "^(lsep_str (List.map devar a) ",")^") "
	^" ) ( "^(exp_droite b)^" ) ( "^(exp_droite c)^" )"
    | Prod_g (a,b,c)  ->
	"Prod_g ("^(lsep_str (List.map devar a) ",")^") "
	^" ) ( "^(exp_droite b)^" ) ( "^(exp_droite c)^" )"
    | Forall(a,b,c) ->
	"Forall ("^(lsep_str (List.map devar a) ",")^") "
	^" ) ( "^(exp_droite b)^" ) ( "^(exp_droite c)^" )"
    | Exists(a,b,c) ->
	"Exists ("^(lsep_str (List.map devar a) ",")^") "
	^" ) ( "^(exp_droite b)^" ) ( "^(exp_droite c)^" )"    
    | _ -> "UNDEF_TYPE"

(** écriture des opérateurs utilisés dans la syntaxe des prédicats *)
and relation_str b =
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
and pred_str b =
  match b with
      Predicat u -> "Predicat ("^(exp_str u)^") "
    | Predicat1 (u,v,w) -> "Predicat1 ("^(exp_str u)
                           ^(relation_str v)^(exp_str w)^") "
    | Qlq (u,v,w) -> "Quelquesoit ("^(lsep_str (List.map devar u) ",")
                     ^(pred_str v)^(pred_str w)^") "
    | EXT (u,v,w) -> "Exists ("^(lsep_str (List.map devar u) ",")
                     ^(pred_str v)^(pred_str w)^") "
    | AND (u,v) -> "AND ("^(pred_str u)^(pred_str v)^") "
    | _ -> failwith "pred_str()"

(** écriture des alias *)
and def_str b =
  match b with
      Definition1 (u,v) -> (exp_gauche_str u)^(exp_str v)
    | Definition2 u -> pred_str u

(** écriture des opérations *)
and oper_str (Oper (c,d,e,Pre f,g)) =
  let u = match c with 
      [] -> "\n\tListe()"
    | _ -> "\n\tListe ("^
	(lsep_str (List.map (fun x -> "(Var "^x^")") (List.map devar c)) " ")^" )"
  and v = match e with
      [] -> "\n\tListe()"
    | _ -> "\n\t	Liste ("^
	(lsep_str (List.map (fun x -> "(Var "^x^")") (List.map devar e)) " ")^" )"
  and w = match f with
      [] -> "\n\tPre()"
      | _ -> "\n\tPre ("^(lsep_str (List.map pred_str f) " ")^" )"
  and x = "Sub" (* sub g *)
  in 
    "\n\tOper ("^u^"Var("^(devar d)^")"^v^w^x^" )"

(** écriture d'une machine B *)
and const_str b =
  match b with
      Machine(a, Sets c, Uses d, Extends e, Includes f, Promotes g, Definitions h,
	    Variables i, Invariant j, Initialisation k, Operations l) ->
	"Machine (\n\t"^
	"Var ("^(devar a)^")\n"^
(*
	"Sets ("^(lsep_str (List.map devar c) " ")^")\n\t"^
*)
        "SETS\n"^(entree (separateur (List.map code_sets c) " ^"))^"\n"^
	"Uses ("^(lsep_str (List.map devar d) " ")^")\n\t"^
	"Extends ("^(lsep_str (List.map devar e) " ")^")\n\t"^
	"Includes ("^(lsep_str (List.map devar f) " ")^")\n\t"^
	"Promotes ("^(lsep_str (List.map devar g) " ")^")\n\t"^
	"Definitions ("^(lsep_str (List.map def_str h) " ")^")\n\t"^
	"Variables ("^(lsep_str (List.map devar i) " ")^")\n\t"^
	"Invariant ("^(lsep_str (List.map pred_str j) " ")^")\n\t"^
	"Initialisation (" (* ??? *) ^")\n\t"^
	"Operations ("^(lsep_str (List.map oper_str l) " ")^")\n         )"
    | _ -> failwith "const_str()"
	
