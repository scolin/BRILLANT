
open Amn;;

(**********syntaxe abs -->syntaxe concrete des types*****************)

let rec code_type u = 
  match u  with
    String->"STRING"
  | Nat-> "NAT"
  | Nat1->"NAT1"
  | Entier-> "Z"
  | Var2 v-> v
  | Nat2 v-> v
  | SEQ(v)->"seq("^(code_type v)^")" 
  | SEQ1(v)->"seq1("^(code_type v)^")" 
  | POW(v)->"POW("^(code_type v)^")"
  | POW1(v)->"POW1("^(code_type v)^")"
  | Bool->"BOOL";;

(*********************Codage des relations*****************)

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
          
(*************Codage des expression gauche************************)

let code_exp_gauche u =
  match u with
    Ima(a,b)-> (devar a)^"("^(devar b)^")"
  | Val a->devar(a)
;;

(*************Codage op_bin**********************)

let code_oper = function
    Closure -> "closure"
  | Card_b -> "card"
  | Intersection_b -> "/\\"
  | Union_b -> "\\/"
  | Difference_b -> "-"
  | First_b -> "first"
  | Last_b -> "tail"
  | Vide -> "{}"
  | Equal_b -> "="
  | Sup_b -> ">"
  | Low_b -> "<"
  | Supequal_b -> ">="
  | Lowequal_b -> "<="
  | Different_b -> "/="
  | Multiply_b -> "*"
  | Divide_b -> "/"
  | Plus_b -> "+"
  | Minus_b -> "-"
  | And_b -> " & "
  | Or_b -> " or "
  | Implies_b -> " => "
  | Not_b -> "not"
  | Belong_b -> ":"
  | Inclusion_b -> "<:"
  | Addition->"\/"
  | Resdom->"<|"
  | Produit_cartesien->"*"
  | Antirestriction->"<<|"
  | Soustraction->"-"
  | CoAntirestriction->"|>>"
  | Produit_parallel->"||"
  | Produit_direct->"><"
  | Composition->";"
  | Surcharge->"<+"
  | _ -> ""
;;

(**********rajouter un separateur entre des elets d'une liste************)

let rec separateur k t =
  match k with
    []->[]
  | u::v->
      match v with
        []->[u]
      | h::g -> (u^" "^t)::(separateur v t);;

(*******************Concatener une liste de string****************************)

let rec list_string l = 
  match l with
    []-> ""
  | u::v ->u^(list_string v);;

(**************Codage expression droite*******************)

let rec code_exp_droite u = 
  match u with
    Exp_rel (a,b,c)->
      begin
        match b with
            Composition->"("^code_exp_droite(a)^code_oper(b)^code_exp_droite(c)^")"
          | Resdom->"("^code_exp_droite(a)^code_oper(b)^code_exp_droite(c)^")"
	  | _->code_exp_droite(a)^code_oper(b)^code_exp_droite(c)
      end
  | Par_list a -> list_string (separateur (List.map (code_exp_droite) (a)) ",")
  | Ran a->"ran("^code_exp_droite(a)^")"
  | Type_base a->code_type a
  | Val_av a -> code_exp_droite a^"$0"
  | Dom a->"dom("^code_exp_droite(a)^")"
  | Inv a->"("^code_exp_droite(a)^")~" 
  | Ens a ->"{"^(code_exp_droite a)^"}"
  | Rel(a,b,c)->"("^code_exp_droite(a)^code_fonct(b)^code_exp_droite(c)^")"
  | Tuple(a,b)->(code_exp_droite a)^"|->"^(code_exp_droite b)
  | Ima2(a,b)->(code_exp_droite a)^"("^code_exp_droite b^")"
  | Ima3(a,b)->(code_exp_droite a)^"["^code_exp_droite b^"]"
  | Op_bin(a,b,c) -> code_exp_droite a^code_oper b^code_exp_droite c
  | Op_un(a,b) -> code_oper a^"("^code_exp_droite b^")"
  | Empty_set -> "{}"
  | If_exp_b (a,b,c) -> "IF "^code_exp_droite a^" THEN"^"\n"^code_exp_droite b^"\n"^"ELSE"^"\n"^code_exp_droite c^"\n"
  | Def_set(a,b) -> "{"^list_string (separateur (List.map (devar) (a)) ",")^" | "^code_exp_droite b^" }"
  | Union_q (a,b,c) -> "UNION("^list_string (separateur (List.map (devar) (a)) ",")
      ^").("^code_exp_droite b^" | "^code_exp_droite c^" )"
  | Inter_q (a,b,c) -> "INTER("^list_string (separateur (List.map (devar) (a)) ",")
      ^").("^code_exp_droite b^" | "^code_exp_droite c^" )"
  | Sum_g (a,b,c) -> "SIGMA("^list_string (separateur (List.map (devar) (a)) ",")
      ^").("^code_exp_droite b^" | "^code_exp_droite c^" )"
  | Prod_g (a,b,c)  -> "PI("^list_string (separateur (List.map (devar) (a)) ",")
      ^").("^code_exp_droite b^" | "^code_exp_droite c^" )"
  | Forall_b(a,b,c)->"!("^list_string (separateur (List.map (devar) (a)) ",")
      ^").("^(code_exp_droite b)^"=>"^(code_exp_droite c)^")"
  | Exists_b(a,b,c)->"#("^list_string (separateur (List.map (devar) (a)) ",")
      ^").("^(code_exp_droite b)^" & "^(code_exp_droite c)^")"
  (*| _ -> failwith "code_exp_droite()"*)
;;

let code_relation u =
  match u with
    Inclut->"<<:"
  | Inclut_ou_egale->"<:"
  | Appartient->":"
  | Different->"/="
  | Egale->"="
  | Est_def->"=="
  | Inferieure->"<"
  | No_appart->"/:"
  | _ -> ""
;;
                                    
(**********************Codage des Predicats*********************)

let rec code_pred u =                 
  match u with
    Predicat v -> code_exp_droite v
  | Predicat1 (v,r,t)->code_exp_droite(v)^code_relation(r)^code_exp_droite(t)
  | Predicat2 (v,u,t,x,p)->                   
      code_exp_droite(v)^(code_relation u)^code_exp_droite(t)^(code_fonct x)^code_exp_droite (p)
  | Predicat3(a,b)->code_exp_droite(a)^"("^code_exp_droite(b)^")"
  | Predicat4 s->s
  | Qlq(a,b,c)->"!("^list_string (separateur (List.map (devar) (a)) ",")^").("^(code_pred b)^"=>"^(code_pred c)^")"
  | AND (a,b)->"("^(code_pred a)^" & "^(code_pred b)^")"
  | OR (a,b)->"("^(code_pred a)^" or "^(code_pred b)^")"
  | EXT(a,b,c)->"#("^list_string (separateur (List.map (devar) (a)) ",")^").("^(code_pred b)^" & "^(code_pred c)^")"
;;


(******entree est une fonction ecrivant dans un fichier un ens de lignes*****)

let rec entree h =
  match h with
      []->""
    | u::v-> "\t"^u^"\n"^entree v
;;

(**********************Codage des definitions************************)

let rec codage_def e =
  match e with
    [] ->[]
  | (Definition1 (a,c))::v ->
      ((code_exp_gauche a)^"=="^(code_exp_droite c))::(codage_def v)
  | (Definition2 a)::v -> (code_pred a)::(codage_def v);;

(*******************Coder les subtitutions************************)

let rec string_Sub d =                                      
  match d with
      (Sub(a,b))-> "\t"^((code_exp_gauche a)^":="^(code_exp_droite b))
    | (Subst(a,b))-> "\t"^((code_exp_droite a)^":="^(code_exp_droite b))
    | Dev_tq(a,b)-> 
	"\t"^list_string (separateur (List.map (devar) (a)) ",")^
	" :( "^(code_exp_droite b)^" )"
    | (If(a,b,c))->
	"\t"^
        ("IF "^(code_pred a))^"\n"^
        "\tTHEN"^"\n"^
	string_Sub b ^"\n"^
        "\tELSE"^"\n"^
	string_Sub c ^
	"\tEND"^"\n"
    | Any_b(a,b,c) ->
        "\t" ^
        ("ANY ") ^
        list_string (separateur  (List.map devar a) ",") ^ 
        (" WHERE") ^
        "\n" ^
        entree (separateur(List.map code_pred (b)) "&") ^ 
        ("\n\tTHEN") ^
        "\n" ^
        string_Sub c  ^
        "\n\tEND" ^
        "\n"
    | (SELECT((a,b),c))->
	let rec trt_branche_select s=
	  begin
            match s with
		[]->""
	      | (x,v)::w->
		  if x=[] 
		  then
                    "\t" ^
		  "ELSE" ^
                    "\n" ^
                    "\t" ^ string_Sub v  ^
		    "\tEND"
 		  else
		    "\t" ^
		    ("WHEN  "^(code_pred (List.hd x))) ^
		    "THEN" ^
                    string_Sub v  ^
		    trt_branche_select w  ^
                    "\n" ^
                    "\t" ^
		    "END" ^
                    "\n"
	  end
	in
          "\t" ^		      
          ("SELECT "^(code_pred a)) ^
          "\n\tTHEN " ^ "\n" ^
          string_Sub b  ^
          "\n" ^ 
	  trt_branche_select c
    |  SKIP->
         "\t" ^
         "skip" ^
         "\n"
    | (Appel1(a,b))->
        "\t" ^                                
        ((devar a)^"("^(list_string(separateur (List.map devar b) ","))^")")
    | (Parallel a)->
	begin
          match a with
              []->""
            | x::y-> 
		begin
		  match y with
		      []-> (*"\t"*) "" ^ string_Sub x 
		    | _->
			(*"\t"*) "" ^
			string_Sub x  ^
			"  ||" ^
			"\n" ^
			string_Sub (Parallel y)
		end
	end
;;

let string_oper (Oper(r, e, a,Pre c, d))=
  let u =
    match r with 
	[] -> ""
      | _ ->
 	  (list_string(separateur (List.map devar r) ","))  ^
	  "<--"
  and v =
    match a with
	[] -> "=\n"
      | _ ->
	  "(" ^
	  (list_string(separateur (List.map devar  a) ","))  ^
	  ")=" ^
	  "\n"
  and w =
    match c with
	[] -> "BEGIN"
      | _ ->
	  "PRE" ^
	  "\n" ^
	  entree (separateur (List.map code_pred (c)) "&") ^
	  "THEN"    
  and x =
    "\n" ^
    string_Sub d  ^
    "\n" ^
    "END"
  in u^(devar e)^v^w^x
;;

 let rec string_liste_oper l=
  match l with
      [] -> ""
    | u::v ->
	match v with
            [] -> string_oper u 
	  | _ -> 
     	      string_oper u ^ " ;" ^ 
	      "\n" ^
	      "\n" ^
	      string_liste_oper v
 ;;

(**********************Codage des sets************************)

let codage_sets e =
  match e with
  | Set1 a -> devar a
  | Set2 a -> code_exp_droite a
;;
      
(********************Coder les differentes clauses*******************)

let string_clauses(Sets b,Uses c,Extendes c1,Includes d, Promote j, Definition  e, Variables(f),Invariant(g),Initialisation(h),Operation(i)) =
  let v1 =
    match b with
	[] -> ""
      | _ ->
          ("SETS") ^
          "\n" ^
          entree( separateur (List.map codage_sets b) " ^") ^  
          "\n"
  and v2 =
    match c with
	[] -> ""
      | _ ->
          "\n" ^
          ("USES") ^
          "\n" ^
          entree (separateur  (List.map devar c) ",") ^
          "\n"
  and v3 =
    match c1 with
	[] -> ""
      | _ ->
          ("EXTENDS") ^
          ("\n") ^
          entree (separateur (List.map devar c1) ",") ^
          ("\n")
  and v4 =
    match d with
	[] -> ""
      | _ -> 
          ("INCLUDES") ^
          ("\n") ^
          entree (separateur (List.map devar d) ",") ^
          ("\n")
  and v5 =
    match j with
	[] -> ""
      | _ ->    
          ("PROMOTES") ^
          ("\n") ^
          entree(separateur (List.map devar j) ",") ^
          ("\n")    
  and v6 =
    match e with
	[] -> ""
      | _ ->
          ("DEFINITIONS") ^    
          ("\n") ^
          entree(separateur( codage_def (e)) " ^") ^
          ("\n")
  and v7 =
    match f with
	[] -> ""
      | _ ->
          ("VARIABLES") ^
          ("\n") ^
          entree(separateur (List.map devar f) ",") ^                             
          ("\n")
  and v8 =
    match g with
	[] -> ""
      | _ ->
          ("INVARIANT") ^          
          ("\n") ^
          entree(separateur(List.map code_pred (g)) "&") ^
	  ("\n")
  and v9 =
    match h with
	Parallel [] -> ""
      | _ ->           
          ("INITIALISATION") ^          
          ("\n") ^
          string_Sub h
  and v10 =
    match i with
	[] -> ""
      | _ ->
          ("\nOPERATIONS") ^          
          ("\n") ^       
          string_liste_oper (i)  ^                           
          ("\n")
  in
    v1^v2^v3^v4^v5^v6^v7^v8^v9^v10^"\nEND\n"   

(*************************Coder une machine**************************)

let rec string_machine u =
  match u with
    (Mache(a,Sets b,Uses c,Extendes c1, Includes d, Promote j, Definition  e, Variables(f),Invariant(g),Initialisation(h),Operation(i)))
	-> ("\nMACHINE " ^ devar(a)) ^ ("\n") ^ string_clauses (Sets b,Uses c,Extendes c1,Includes d, Promote j, Definition  e, Variables(f),Invariant(g),Initialisation(h),Operation(i))
  | (Refinement(a, a1,Sets b,Uses c,Extendes c1, Includes d, Promote j, Definition  e, Variables(f),Invariant(g),Initialisation(h),Operation(i)))
	-> ("\nREFINEMENT " ^ devar(a)) ^ ("\nREFINES " ^ devar(a1)) ^ ("\n") ^ string_clauses (Sets b,Uses c,Extendes c1,Includes d, Promote j, Definition  e, Variables(f),Invariant(g),Initialisation(h),Operation(i))


