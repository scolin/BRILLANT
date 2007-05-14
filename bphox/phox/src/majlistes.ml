(* gestion de la liste des candidats *)
(* c'est ici que se fait le test de tautologie *)
(* et une subsomption pour les candidates *)

open Typespoids
open Logic
open Types 

module Majlistes(Logic:Logic) = struct
  open Logic
  module Ty = Types(Logic)
  open Ty

(* teste si a est une tautologie *)

let tauto c =

  let non_vide_inter l1 l2 =
    List.exists (fun g -> List.exists (fun f -> equal_formula f g) l1) l2
  in

  let lp = c.litx_pos in
  let ln = c.litx_neg in

  non_vide_inter lp ln



(* teste la subsomption *)
(* pour l'instant sans unification *)

let subsume c1 c2 =

  let rec subs l1 l2 =
    match l1 with
    | [] -> true
    | f::l1
      ->
	if
	  List.exists (fun g -> equal_formula f g) l2
	then
	  subs l1 l2
	else
	  false
  in

  let lp1 = c1.litx_pos in
  let lp2 = c2.litx_pos in
  let ln1 = c1.litx_neg in
  let ln2 = c2.litx_neg in

  (subs lp1 lp2) & (subs ln1 ln2)



(* Mise à jour de la liste cndats en fonction de la clause donnée *)

let majcndats cdt cndts djvus =

  let b = ref true in

  let rec ajoute c liste nmax =

     (* nmax    : on a le droit d'ajouter nmax éléments a priori *)
     (* c,liste : on ajoute c à liste, si on a le droit *)
     (*         on trie la liste par poids croissants *)

    match (nmax,liste) with
    | (0,_) (* on n'a pas le droit : la liste doit être coupée *)
      ->let _ = taillecndats:= (!maxcndts) in []
    | (_,[]) (* on a le droit d'ajouter à partir d'ici *)
      ->
	if
	  !b=true
	then (* on peut ajouter l'élément *)
	  let _ = taillecndats:= (!taillecndats +1) in
	  let _ = pdsmax_cndats:=c.poids in
	  [c]
	else (* on n'a plus rien à ajouter *)
	  []
    | (n,a::reste)
      ->
	match (ordre a c) with
	| neg when neg<0 (* la candidate est plus lourde *)
	  ->
	    if
	      subsume c a
	    then (* on enlève a *)
	      let _ = taillecndats:= (!taillecndats -1) in
	      ajoute c reste n
	    else (* on garde a *)
	      let _ = pdsmax_cndats:=a.poids in
	      a::(ajoute c reste (n-1))
	| 0 (* le poids est le même - est-ce important ici ? même chose pour l'instant *)
	  ->
	    if
	      subsume c a
	    then (* on enlève a *)
	      let _ = taillecndats:= (!taillecndats -1) in
	      ajoute c reste n
	    else (* on garde a *)
	      let _ = pdsmax_cndats:=a.poids in
	      a::(ajoute c reste (n-1))
	| pos when pos>0 (* la candidate est plus légère *)
	  ->
	    if
	      !b=true
	    then (* on n'a pas encore ajouté la clause *)
	      let _ = b:=false in (* on l'ajoute alors *)
	      let _ = taillecndats:= (!taillecndats +1) in
	      let _ = pdsmax_cndats:=c.poids in
	      c::(ajoute c liste (n-1))
	    else (* on l'a ajouté *)
	      if
		subsume c a
	      then
		let _ = taillecndats:= (!taillecndats -1) in
		ajoute c reste n
	      else
		let _ = pdsmax_cndats:=a.poids in
		a::(ajoute c reste (n-1))
	| _ -> assert false
  in

  let majaux cdt =
    match cdt with 
    | c when List.exists (fun cd -> c.litx_pos=cd.litx_pos & c.litx_neg=cd.litx_neg) cndts
               (* si la clause fait déjà partie des candidats, on ne fait rien *)
      ->cndts
    | c when List.exists (fun cd -> c.litx_pos=cd.litx_pos & c.litx_neg=cd.litx_neg) djvus
               (* idem pour les déjà vues *)
      ->cndts
    | _
      ->(ajoute cdt cndts !maxcndts)
  in

  b:=true; (* indique que l'on doit ajouter la clause *)
  if
    cdt.litx_neg=[] & cdt.litx_pos=[]
  then
    (empty_clause:=cdt.numero;
     raise Proved);
  if
    not (tauto cdt)
  then
    if
      (ordrepoids cdt.poids !pdsmax_global)<=0 (* le poids ne doit pas être trop important *)
    then
      if
	(compare !taillecndats !maxcndts)<0
      then  (* on n'a pas atteint la taille limite de cndats *)
	majaux cdt
      else  (* on l'a atteint *)
	if
	  (ordrepoids cdt.poids !pdsmax_cndats)<=0 (* il faut alors que le poids soit plus faible que le max *)
	then
	  majaux cdt
	else
	  cndts
    else
      cndts
  else
    cndts



(* gestion de la liste des djvues *)

let majdjvues cdt djvus =

  let rec aux a l =
    match l with
    | []
      ->[]
    | e::reste
      ->
	if
	  subsume a e
	then
	  aux a reste
	else 
	  e::(aux a reste)
  in

  cdt::(aux cdt djvus)
end
