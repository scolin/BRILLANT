open Typespoids

open Logic
open Typespoids
open Types

module Prover(Logic:Logic) = struct
  open Logic
  module Ty = Types(Logic)
  open Ty
  module Af = Affichage.Affichage(Logic)
  open Af
  module Maj = Majlistes.Majlistes(Logic)
  open Maj

(* Avoir deux poids ? Un structurel, et un de 'hint' ? *)
(* peut aider pour la subsomption ?? *)

exception Build_fails

(* clause de base vide *)

let initclause =
  { litx_pos = []       ;
    litx_neg = []       ;
    poids    = initpoids (Some 0) ;
    vientde  = Donne    ;
    numero   = 0
  }



(* crée un nouveau numéro de clause *)

let new_num_clause =
  let c = ref 0 in
  (fun () -> let n = !c+1 in  c:=n; n) 



(* Transforme une liste de formules en deux listes *)
(* Sans négation, liste des positives et liste des négatives *)

let pos_neg_list liste =
	
  let rec p_n_l liste lp ln =
    match liste with
    | [] -> (lp,ln)
    | f::liste
      ->
	let f = elim_2_neg f in
	if
	  negative_formula f
	then
	  p_n_l liste lp ((elim_neg f)::ln)
	else
	  p_n_l liste (f::lp) ln
  in

  p_n_l liste [] []



(* donne une liste de renommage à partir d'une clause *)
(* C'est à dire donne un renommage pour les variables libres de l'autre clause *)

let get_renaming_clause rename clause =

  let rec get_renaming_formula_list nename flist =
    match flist with
    | []
      ->
	rename
    | form::flist
      ->
	let rename = get_renaming_formula rename form in
	get_renaming_formula_list rename flist
  in

  let rename = get_renaming_formula_list rename clause.litx_neg in
  let rename = get_renaming_formula_list rename clause.litx_pos in
  rename



(* donne de nouveaux noms aux variables libres de l'autre clause *)
(* se fait avant toute unification, ie toute résolution *)

let rename_clause rename clause =

  let rec funa acc fs =
    match fs with
    | [] -> acc (* remarque : inverse la liste *)
    | f::fl ->
	let f = rename_formula rename f in
	funa (f::acc) fl
  in

  let nl = funa [] clause.litx_neg in
  let pl = funa [] clause.litx_pos in
  {clause with litx_neg = nl ; litx_pos = pl}



(* crée la liste des clauses hypothèses *)
(* inutile de renomer les variables *)
(* met à jour la valeur de maxpds_cndats *)

let rec add_hyplist_to_cndats hyps =
  match hyps
  with
  | [] -> ()
  | (e,n)::hyps
    ->
      let e = elim_2_neg e in
      if
	negative_formula e
      then
	let e = elim_neg e in
	if
	  is_true e
	then
	  raise Proved (* cela signifie que la formule est Faux donc on a la clause vide *)
	else
	  (let pds = initpoids n in
	  cndats:=majcndats {initclause with litx_neg = [e] ; numero = new_num_clause () ; poids = pds} !cndats !djvues;
	  pdsmax_cndats := max !pdsmax_cndats pds;
	  add_hyplist_to_cndats hyps)
      else
	if
	  is_true e
	then
	  add_hyplist_to_cndats hyps (* cela signifie que la formule est Vrai donc pas de nouvelle clause *)
	else
	  (let pds = initpoids n in
	  cndats:=majcndats {initclause with litx_pos = [e] ; numero = new_num_clause () ; poids = pds} !cndats !djvues;
          pdsmax_cndats := max !pdsmax_cndats pds;
	  add_hyplist_to_cndats hyps)



(* crée la clause pour le but *)

let add_goal_to_cndats goal =
  let goal = negate_formula goal in
  let goal = elim_2_neg goal in
  if
    negative_formula goal
  then
    let goal = elim_neg goal in
    if
      is_true goal
    then
      raise Proved (* cela signifie que le but est Vrai donc on a la clause vide *)
    else
      cndats:=majcndats {initclause with litx_neg = [goal] ; numero = new_num_clause ()} !cndats !djvues
  else
    if
      is_true goal
    then
      () (* cela signifie que le but est Faux, donc on est en train de faire une preuve par l'absurde *)
    else
      cndats:=majcndats {initclause with litx_pos = [goal] ; numero = new_num_clause ()} !cndats !djvues



(* trie une liste en otant les doubles et en utilisant une fonction de comparaison *)

let setifie cmp l =

  let rec canonical lis =
     match lis with
       x::(y::_ as rest) -> cmp x y < 0 & canonical rest
     | _ -> true
  in
  
  let rec unique l =
    match l with
      (x::(y::_ as ys)) -> if cmp x y = 0 then unique ys else x::(unique ys)
    | _ -> l
	
  in  
  
  if canonical l then l else unique (List.sort cmp l)



(* Comparaison de formules *)

let compare_formula f1 f2 =
  if equal_formula f1 f2 then 0 else compare f1 f2


(* fonction de merge qui évite de créer des paires en mergeant deux listes sans paires *)
(* sans unification *)

let rec merge_perso cmp l1 l2 =
  
  match l1, l2 with
  | [], l2 -> l2
  | l1, [] -> l1
  | h1 :: t1, h2 :: t2 ->
      (match cmp h1 h2 with
      | o when o<0 -> h1 :: merge_perso cmp t1 l2
      | o when o>0 -> h2 :: merge_perso cmp l1 t2
      | _          -> h1 :: merge_perso cmp t1 t2)



(* ajoute deux listes de formules (pos et neg) dans une clause *)
(* les listes l1 et l2 sont supposées sans paire et triées par compare *)
(* l'ordre sera sans doute différente, et proviendra de la logique *)

let add_lists_formulae l1 l2 clause =
  {clause with
   litx_pos=merge_perso compare_formula (setifie compare_formula l1) (setifie compare_formula clause.litx_pos) ;
   litx_neg=merge_perso compare_formula (setifie compare_formula l2) (setifie compare_formula clause.litx_neg)}



(* même chose, mais avec une fonction de comparaison qui dépend du signe du littéral *)

let add_lists_formulae_cond cmp l1 l2 clause =
  {clause with
   litx_pos=merge_perso (cmp true)  (setifie compare_formula l1) (setifie compare_formula clause.litx_pos) ;
   litx_neg=merge_perso (cmp false) (setifie compare_formula l2) (setifie compare_formula clause.litx_neg)}



(* recollement de deux clauses après une unification *)
(* On suppose que l est positif pour c1 et négatif pour c2 *)
(* autrement dit, on fait disparaître l positif en c1 et négatif en c2 *)
(* n est la taille de l'unificateur *)
(* lp et ln sont des listes de formules à ajouter, conditions à l'unification *)

let merge n l c1 c2 lp ln =
  (* attention : peut-on avoir True ou False ? *)
  (* A priori non... *)
  (* Sinon ça change, car la clause peut être une tautologie (cas True) *)
  (* ou contenir des éléments inutiles (False) *)
  let clause =
    add_lists_formulae_cond
      (fun b f1 f2 ->
	match b with
	| true  -> if equal_formula l f1 then 0 else compare_formula f1 f2
	| false -> if equal_formula l f2 then 0 else compare_formula f1 f2)
      (lp@c1.litx_pos)
      (ln@c1.litx_neg)
      c2
  in
  (* autrefois : let clause = add_lists_formulae lp ln clause in *)
  {clause with poids = pds_res ~n:n ~c1w:c1.poids ~nc1:((List.length c1.litx_pos) +(List.length c1.litx_neg)) ~c2w:c2.poids ~nc2:((List.length c2.litx_pos) +(List.length c2.litx_neg)) ~l:(size l) ; numero = new_num_clause ()}



(* itère une fonction sur un littéral et le reste de sa clause *)
(* en faisant des décompositions avec les règles *)
(* b est un booléen qui indique si le littéral est positif ou négatif ( true / false ) *)

let rec iter1 literal b c f =

  if
    c.poids> !pdsmax_global
  then
    () (* le poids est déjà trop important, on coupe la branche *)
  else
    (f literal b c;

     let decomp_list = get_rule literal b in

     let f_aux w name lp ln =
        (* applique inter1 aux littéraux de lp et ln, en modifiant c *)

       let pds = pds_rule ~pds:c.poids ~wr:w ~useagain:(match c.vientde with Decomp(_,_,s) when s=name -> true | _ -> false) in

       let rec f_pos lp nc =
	 match lp with
	 | [] -> ()
	 | l::lp
	   ->iter1 l true {nc with litx_pos = List.filter (fun form -> not (equal_formula l form)) nc.litx_pos } f;
	     f_pos lp nc
       in

       let rec f_neg ln nc =
	 match ln with
	 | [] -> ()
	 | l::ln
	   ->iter1 l false {nc with litx_neg = List.filter (fun form -> not (equal_formula l form)) nc.litx_neg } f;
	     f_neg ln nc
       in

       match lp,ln with
       | [],[] ->
	   if
	     !trace_proof
	   then
	     let new_clause = { c with poids = pds ; vientde = Decomp(c.numero,literal,name) ; numero = new_num_clause () } in
	     (allclauses:=new_clause::(!allclauses);
	      cndats:=majcndats new_clause !cndats !djvues)
	   else
	     cndats:=majcndats c !cndats !djvues
               (* le littéral disparaît (equiv à Faux) si la clause est vide alors prouvé *)
       | _,_ ->
	   let new_clause = { add_lists_formulae (setifie compare lp) (setifie compare ln) c
			    with poids = pds ; vientde = Decomp(c.numero,literal,name) ; numero = new_num_clause () } in
	   (if !trace_proof then allclauses:=new_clause::(!allclauses);
	    f_pos lp new_clause;
	    f_neg ln new_clause)

     in

     let rec use_rules declist =
       match declist with
       | []
	 -> ()
       | (rw,ll,name)::declist
	 ->
	   let lp,ln = pos_neg_list ll in
           (* on triera lp en mettant true devant *)
           (* on peut utiliser un try with *)
           (* puis on triera (si true n'a pas été trouvé) ln en mettant true devant aussi *)
	   if
	     List.exists (fun f -> is_true f) lp
	   then
	     use_rules declist
	   else
	     let ln = List.filter (fun f -> not (is_true f)) ln in
	     f_aux rw name lp ln;
	     use_rules declist
     in

     use_rules decomp_list)


(* itère iter1 sur la clause *)

let iter2 c f =

  let rec aux_p cg l cd =
    match cd with
    | [] -> iter1 l true {c with litx_pos = cg} f (* l'ordre n'est pas conservé ! a faire ! *)
    | l'::cd'
      ->iter1 l true {c with litx_pos = (cg@cd)} f; (* idem ! *)
	aux_p (l::cg) l' cd'
  in

  let rec aux_n cg l cd =
    match cd with
    | [] -> iter1 l false {c with litx_neg = cg} f (* idem ! *)
    | l'::cd'
      ->iter1 l false {c with litx_neg = (cg@cd)} f; (* idem ! *)
	aux_n (l::cg) l' cd'
  in

  let pl = c.litx_pos in
  let nl = c.litx_neg in

  (match pl with
  | [] -> ()
  | hd::tl -> aux_p [] hd tl);

  (match nl with
  | [] -> ()
  | hd::tl -> aux_n [] hd tl)


(* applique une substitution à une clause *)

let apply_subst_clause subst clause =
  {clause with
   litx_pos = List.map (fun f -> apply_subst subst f) clause.litx_pos;
   litx_neg = List.map (fun f -> apply_subst subst f) clause.litx_neg}
   (* peut-on rendre négative une formule ici ? *)



(* construit la résolvante entre deux clauses connaissant les littéraux *)
(* On suppose que l1 est positif pour c1 et l2 négatif pour c2 *)
(* renvoie n,c1,c2,lit après l'unif s'il y a un resolvant *)
(* où n est la taille de l'unificateur *)
(* lève l'exception Build_fails sinon *)
(* lit est utile pour merge *)

let build_resolvante c1 l1 c2 l2 =

  (* on renomme d'abord les littéraux *)
  let ren = get_renaming_formula empty_renaming l1 in
  let ren = get_renaming_clause ren c1 in
  let l2 = rename_formula ren l2 in

  try
    (if
      !verbose>=2
    then
      (Format.print_string "On tente l'unif de '";
       print_formula l1;
       Format.print_string "' et '";
       print_formula l2;
       Format.print_string"'";
       Format.print_newline ()));
    let n,subs,l,ll = unif l1 l2 in
    let lp,ln = pos_neg_list ll in

    (* on renome ensuite le reste des clauses *)
    let c2 = rename_clause ren c2 in

    (* on applique la substitution aux clauses *)
    let c1 = apply_subst_clause subs c1 in
    let c2 = apply_subst_clause subs c2 in

    n,l,c1,c2,lp,ln

  with
  | Unif_fails -> raise Build_fails



(* crée et ajoute une clause candidate obtenue par résolution *)
(* On suppose que l1 est positif pour r1 *)
(* et l2 est négatif pour r2 *)

let add_resol c1 l1 c2 l2 =

  try
    let n,l,c1,c2,lp,ln = build_resolvante c1 l1 c2 l2 in
    if
      !verbose>=1
    then
      (Format.print_string "unification réussie\n";
       Format.print_string "l = ";
       print_formula l;
       Format.print_newline();
       Format.print_string "c1 = ";
       print_clause c1 ; Format.print_newline ();
       Format.print_string "c2 = ";
       print_clause c2 ; Format.print_newline ());
    let clause = { merge n l c1 c2 lp ln
		 with vientde = Resol(c1.numero,c2.numero,l) ; numero = new_num_clause () } in
    if
      !trace_proof
    then
      allclauses:=clause::(!allclauses);
    if
      !verbose>=1
    then
      (Format.print_string "clause obtenue = ";
       print_clause clause ; Format.print_newline ());
    cndats:=majcndats clause !cndats !djvues
  with
  | Build_fails -> ()



(* Fait toutes les résolutions possibles entre deux clauses *)

let all_resol c1 c2 =
  if
    c1=c2
  then
    iter2
      c1
      (fun l1 b1 r1
	->iter2
	    c2
	    (fun l2 b2 r2 
	      ->match b1,b2 with
	      | (true,false) -> add_resol r1 l1 r2 l2
	      | (false,true) -> () (* on évite la liste double quand les clauses sont égales *)
	      | (_,_) -> () ))
  else
    iter2
      c1
      (fun l1 b1 r1
	->iter2
	    c2
	    (fun l2 b2 r2 
	      ->match b1,b2 with
	      | (true,false) -> add_resol r1 l1 r2 l2
	      | (false,true) -> add_resol r2 l2 r1 l1
	      | (_,_) -> () ))



(* prendre au maximum n éléments d'une liste *)

let rec list_sub l n =
  match (l,n) with
   | (_,0)        -> []
   | ([],_)       -> []
   | (a::reste,_) -> a :: (list_sub reste (n-1))



(* fonction principale de résolution *)

let prove hyp_list goal =

  let rec res u =
    match !cndats with
    | []
      ->raise Prove_fails
    | _
      ->
	(let cdt = List.hd !cndats in
	if !trace_proof then allclauses:=cdt::(!allclauses);
	cndats := List.tl !cndats;
	taillecndats:= (!taillecndats)-1;
	djvues:= majdjvues cdt !djvues; (* attention : cdt ne doit pas être subsumée *)
	List.iter
	  (fun a -> all_resol a cdt)
          (!djvues);
	if
	  !verbose>=1
	then
          (Format.print_string "Les clauses déjà vues :";
	   Format.print_newline();
           print_clause_list !djvues;
	   Format.print_newline();
	   Format.print_string "taille djvues : ";
	   Format.print_int (List.length !djvues);
	   Format.print_newline();
	   Format.print_string "taille taillecndats : ";
	   Format.print_int !taillecndats;
	   Format.print_newline();
	   Format.print_newline();
           Format.print_string "Les clauses candidates :";
	   Format.print_newline();
           print_clause_list (list_sub !cndats 4);
           Format.print_string "?(exit pour arrêter - c pour ne plus arrêter - entrée sinon) ";
	   Format.print_flush();
	   let c = read_line () in
           match c with
	   | "exit" -> raise (Failure "Sortie")
	   | "c" -> (verbose:=0; res ())
           | _ -> res ())
        else
          res ())
  in

  let v = !verbose in

  try
    djvues:=[];
    cndats:=[];
    taillecndats := 0;
    if !trace_proof then (allclauses:=[] ; empty_clause:=0);
    add_hyplist_to_cndats hyp_list;
    add_goal_to_cndats goal;

    res ();
    
  with
  | (Failure "Sortie")
    ->Format.print_string "Calcul arrêté";
      Format.print_newline();
      verbose:=v;
      raise Prove_fails
  | Prove_fails
    ->Format.print_string "La formule n'est pas prouvée (plus de candidats)";
      Format.print_newline();
      verbose:=v;
      raise Prove_fails
  | Proved
    ->
      Format.print_string "La formule est vraie";
      Format.print_newline();
      verbose:=v;
      if
	!verbose>=1 & !trace_proof
      then
	(Format.print_string "Voici la preuve :";
	 Format.print_newline();
	 print_proof !empty_clause !allclauses);
      ()
  | e -> raise e

end
