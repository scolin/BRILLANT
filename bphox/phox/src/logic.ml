open Basic
open Data_base.Object
open Types.Base
open Types
open Lexer
open Parser
open Lambda_util
open Af2_basic
open Interact
open Local
open Print
open Typing
open Pattern
open Flags

module type Logic =

  sig

    type formula

    exception Unif_fails

    type substitution

    type constraints

    val empty_constraints : unit -> constraints

    val apply_subst : substitution -> formula -> formula

    val unif : constraints -> formula ->  constraints -> formula -> int * substitution *  constraints * formula * formula list
	(* int est la taille de l'unif *)
	(* la liste de formules est la liste des formules conditionnelles sur l'unif *)
        (* la substitutions a été appliquée à ces formules *)
        (* la formule est la formule obtenue également après substitution *)

    val size : formula -> int
	(* taille d'une formule *)

    val is_true : formula -> bool

    exception Metavar (* raised by the next function when the head of the formula is a metavariable *)

    val negative_formula : formula -> bool
        (* test si une formule est une négation par parité du nombre de négations *)
        (* attention : doit renvoyer true si la formule est false *)

    val negate_formula : formula -> formula
        (* rend la négation de la formule i.e. ajoute une négation (affichage) *)
        (* attention à vrai et faux... *)

    val elim_all_neg : formula -> formula
        (* élimine toute les négations d'une formule *)

    type renaming
        (* pour le renommage de variables *)

    val empty_renaming : unit -> renaming

    val get_renaming_formula : renaming -> formula -> renaming
        (* ajoute du renommage pour toutes les variables libres de la formule *)
        (* qui ne sont pas dans renaming *)

    val get_renaming_constraints : renaming -> constraints -> renaming

    val rename_formula : renaming -> formula -> formula
        (* fait le renommage d'une formule en ne renommant que celles qui *)
	(* sont dans renaming *)
	(* laisse les autres variables tel quel *)

    val rename_constraints : renaming -> constraints -> constraints

    val get_rules : constraints -> formula -> bool -> (string * int *  substitution * constraints * formula list) list
	(* donne la liste des règles associées au connecteur principal de la formule *)
	(* int est le 'poids' de la règle *)
        (* les règles peuvent avoir besoin de faire de l'unification d'où substitution *)
        (* string est le nom de la règle *)
	(* le booléen donné indique si formula est pos
 ou neg *)
	(* En effet le prouveur ne travaille qu'avec des formules positives *)

    val print_formula : formula -> unit

    val print_constraints : constraints -> unit

    val equal_formula : formula -> formula -> bool

  end


module Logic = (struct

  type formula = expr

  exception Unif_fails

  type substitution = expr Map.t 

  let apply_subst r f = norm_lsexpr r f []  

  let local = ref None

  let size = term_size

  let unif c1 e1 c2 e2 = 
    let (s1,_,_,_ as save) = get_ulocal () in 
    let l = umatch !cur_local e1 e2 in
    let (s2,_,_,_ as save) = get_ulocal () in 
    let s = Map.fold (fun n e a ->
      if Map.mem n s1 then a else a + size e) s1 0 in
    set_ulocal save;
    s, s2, c1, apply_subst s2 e1, l

  let is_true _ = false

  exception Metavar

  let negative_formula f =
    let rec fn b s = function
	EApp(t,u) -> fn b (u::s) t
      | EAbs(_,t,_) -> assert false
      | EAtom(o,k) as e -> 
	  if o == !not_obj then
	    match s with
	      [u] -> fn (not b) [] u
	    | _ -> assert false
	  else if o == !false_obj then b
	  else if o == !true_obj then not b
	  else if !fis_close o then not b
	  else begin
	    match get_value o with
	      Def _ | Prg _ -> fn b s (norm_sexpr (get_inst (kind_inst o k)) s)
	    | _ -> not b
	  end
      | UVar (p,_) -> (try fn b s (getuvar p) with Not_found -> raise Metavar)
      | UCst (p,_) -> not b 
      | _ -> not b

    in fn true [] f

  let negate_formula f = 
    match f with
      EAtom(o,k) when o == !true_obj -> aobj(!false_obj)
    | EAtom(o,k) when o == !false_obj -> aobj(!true_obj)
    | _ -> EApp(aobj !not_obj, f)

  let elim_all_neg f =
    let rec fn s = function
	EApp(t,u) -> fn (u::s) t
      | EAbs(_,t,_) -> assert false
      | EAtom(o,k) as e -> 
	  if o == !not_obj then
	    match s with
	      [u] -> fn [] u
	    | _ -> assert false
	  else if o == !false_obj then norm_sexpr (aobj !true_obj) s
	  else if o == !true_obj then norm_sexpr (aobj !true_obj) s
	  else if !fis_close o then norm_sexpr e s
	  else begin
	    match get_value o with
	      Def _ | Prg _ -> fn s (norm_sexpr (get_inst (kind_inst o k)) s)
	    | _ -> norm_sexpr e s
	  end
      | UVar (p,_) -> (try fn s (getuvar p) with Not_found -> raise Metavar)
      | e -> norm_sexpr e s

    in fn [] f

  type renaming = expr Map.t 

  let empty_renaming () = 
    let (u,_,_,_) = get_ulocal () in
    u
      
  let add_renaming n k r =
    if Map.mem n r then r else
    begin
      let p = new_uvar () in
      let e = UVar(p,k) in
      Map.add n e r
    end

  let not_norm_info = ref (FVar "")
      
  let not_norm_atom o t0 =
    match get_value o with
      Prg e -> not_norm_info := e; true 
    | Fun e -> not_norm_info := t0; true 
    | Def e -> not_norm_info := e; is_capsule o
  | _ -> false

  let get_renaming_formula r f =
    let rec g acc stack = function
	EApp (t,t') ->
	  g acc (t'::stack) t
      | EAbs (s,t,k) as t0 ->
	  if stack <> [] then g acc [] (norm_sexpr t0 stack) else g acc [] t
      | EAtom (o,_) as t0 when not_norm_atom o t0 -> 
	  g acc [] (norm_sexpr !not_norm_info stack) 
      | UCst _ | Syntax _ | EVar _ | EAtom _ ->
	  List.fold_left (fun x t -> g x [] t) acc stack
      | UVar (p,k)  -> (try g acc stack (getuvar p) with Not_found ->
	  List.fold_left (fun x t -> g x [] t) (add_renaming p k acc) stack)
      | _ ->
	  List.fold_left (fun x t -> g x [] t) acc stack
    in g r [] f
      
  let rename_formula r f =
    norm_lsexpr r f []

  let sequent_to_rules ll gl =
    let gn x = List.map (fun l -> x::l) ll in
    List.fold_left (fun l (_,(e,_,_,_,_)) -> (gn e) @ l) 
      (gn (negate_formula gl.concl)) gl.hyp

  let sequents_to_rules ll gls =
    List.fold_left sequent_to_rules ll gls

  let selflatrevmap f g l =
    let rec fn acc = function
	x::l -> 
	  begin try
	    fn (f x @ acc) l
	  with
	    _ ->
	      g(); fn acc l
	  end
      | [] ->acc
    in
    fn [] l

  let get_rules c f neg =
    let tri =
      {nlim = 4; eqlvl = !Flags.eqdepth; from_trivial = true; first_order = false;
       auto_elim = false; eqflvl = !Flags.eqflvl}      
    in
    if neg then begin
      let gl = {gref = new_ref (); hyp = []; eqns = []; local = empty_local;
		concl = f; ax_test = false; left_test = false;
		done_list=[f], [],  Exprmap.empty; oldhyp = []} in 
      let st = Fin 0 in
      if List.exists (equal_expr gl.concl) !lock_intro then raise Exit;
      let osize = term_size_rec gl.concl in
      let ovar = list_uvar gl.concl in
      let intros =
        let b, l = get_intros (tri.nlim < 0) 
	    gl.eqns gl.local true gl.concl in
        if b then fst (List.split l)@[""] else fst (List.split l)
      in
      print_int (List.length intros);
      print_newline ();
      let did_inv = ref false in
      let save = get_ulocal () in
      selflatrevmap 
	(fun x -> 
	  if !did_inv then raise Exit;
          let lastvar = get_uvar (), get_vvar () in 
          let nr, _ = rule_intro did_inv tri (Names [x,[]]) gl st in
	  print_int (List.length nr);
	  print_newline ();
	  let did_unif = 
	    Set.fold (fun n b -> b or 
	      try let _ = getuvar n in true with Not_found -> false)
	      ovar false
	  in
	  if !did_inv & did_unif then did_inv:=false;
	  let (subst,_,_,_) = get_ulocal () in
	  set_ulocal save;   
	  let clauses = sequents_to_rules [[]] (List.map fst nr) in 
	  let result = List.map
	      (fun cl -> (x,1,subst,c,cl)) clauses
	  in
	  result) 
	(fun () -> set_ulocal save)  
	intros
    end else begin
      []
    end
      

  let print_formula = print_expr

  let equal_formula = equal_expr
    
  type constraints = unit

  let print_constraints _ = failwith "not yet implanted"

  let rename_constraints _ = failwith "not yet implanted"

  let get_renaming_constraints _ = failwith "not yet implanted"

  let empty_constraints _ = failwith "not yet implanted"


end : Logic with type formula = expr and type constraints = unit)
