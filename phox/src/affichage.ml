
open Logic
open Typespoids
open Ptypes

module Affichage(Logic:Logic) = struct
  open Logic
  module Ty = Types(Logic)
  open Ty
  
  let print_clause c =

    let rec afflist l b =
    match l,b with
    | [],_       -> ()
    | f::[],true    -> print_formula f
    | f::[],false   -> print_formula (negate_formula f)
    | f::reste,true -> print_formula f; Format.print_string ", "; afflist reste b
    | f::reste,false-> print_formula (negate_formula f); Format.print_string ", "; afflist reste b
  in

  let lp = c.litx_pos in
  let ln = c.litx_neg in
  let poids = c.poids in
  
  match lp,ln with
  | [],[]
    ->
      (Format.print_string "  : ";
      affpds poids)
  | _,[]
    ->
      (afflist lp true;
      Format.print_string " : ";
      affpds poids)
  | [],_
    ->
      (afflist ln false;
      Format.print_string " : ";
      affpds poids)
  | _,_
    ->
      (afflist lp true;
       Format.print_string ", ";
      afflist ln false;
      Format.print_string " : ";
      affpds poids)



(* Affichage d'une liste de clauses *)

  let print_clause_list lc =
    List.iter (fun c -> print_clause c ; Format.print_newline ()) lc



(* Affichage de l'arbre de preuve *)

  let print_proof num_empty_clause allclause =

    let rec make_proof_tree start listeclauses =
      match listeclauses with
      | clause::listeclauses when clause.numero=start
	->
	  (match clause.vientde with
	  | Donne -> Feuille(clause)
	  | Resol(n1,n2,l) -> N2(clause,l,make_proof_tree n1 listeclauses,make_proof_tree n2 listeclauses)
	  | Decomp(n,l,name) -> N1(clause,l,name,make_proof_tree n listeclauses))
      | clause::listeclauses
	-> make_proof_tree start listeclauses
      | _ -> raise (Failure "Il manque une clause pour faire l'arbre")
    in

    let tree =
      if
	num_empty_clause=0
      then
	Feuille({ litx_pos = []       ;
		  litx_neg = []       ;
		  poids    = initpoids (Some 0) ;
		  vientde  = Donne    ;
		  numero   = 0
		})
      else
	make_proof_tree num_empty_clause allclause
    in
  
    let rec tree_printer string string_size tree =
      match tree with
      | Feuille(clause)
	->
	  (Format.print_string ((String.sub string 0 (string_size-1))^"\\");
				 Format.open_box 1;
				 print_clause clause;
                                 Format.close_box())
      | N1(clause,l,name,t1)
	->
	  (Format.print_string ((String.sub string 0 (string_size-1))^"\\");
        Format.open_box 1;
	print_clause clause;
	Format.print_string (" #dec "^name^" ");
	print_formula l;
	Format.close_box ();
        Format.print_newline ();
        tree_printer (string^" ") (string_size+1) t1)
      | N2(clause,l,t1,t2)
	->
	  (Format.print_string ((String.sub string 0 (string_size-1))^"\\");
	Format.open_box 1;
	print_clause clause;
	Format.print_string " #res ";
	print_formula l;
        Format.close_box ();
        Format.print_newline ();
        tree_printer (string^"|") (string_size+1) t1;
        Format.print_newline ();
        tree_printer (string^" ") (string_size+1) t2)
    in
			      
    tree_printer " " 1 tree ; Format.print_newline ()

end
