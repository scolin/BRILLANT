
type ident = Var of string ;;

let devar (Var a) = a ;;

type uml_type =
	  SEQ of uml_type
	| SEQ1 of uml_type
	| String
	| Nat
	| Entier
	| Nat1
	| Bool
	| Var2 of string
	| Nat2 of string
	| POW of uml_type
	| POW1 of uml_type
	;;

(*********** definition des relations ***********)

type elem_rel =
	  Inclut
	| Inclut_ou_egale
	| Appartient
	| Different
	| Est_def
	| Egale
	| Inferieure
	| No_appart
	| Intersection
	;;
	
type type_relation =
	  Function
	| Partial_fun
	| Relation
	| Partial_inj
	| Partial_bij
	| Partial_sur
	| Bijection
	| Injection
	| Surjection
	;;

(*********** definition des operateurs ***********)

type operateur =
           Closure
        |  Addition
	| Produit_cartesien
	| Antirestriction
	| Soustraction
	| CoAntirestriction
	| Produit_parallel
	| Produit_direct
	| Composition
	| Resdom
	| Surcharge
	| Card_b
	| Intersection_b
	| Union_b
	| Difference_b
	| Symmdiff_b
	| Is_empty_b
	| Count_b
	| First_b
	| Last_b
	| At_b
	| Append_b
	| Prepend_b
	| Vide
	| Equal_b
	| Sup_b
	| Low_b
	| Supequal_b
	| Lowequal_b
	| Different_b
	| Multiply_b
	| Divide_b
	| Plus_b
	| Minus_b
	| And_b
	| Or_b
	| Implies_b
	| Not_b
	| Belong_b
	| Inclusion_b
	;;
    
(*********** definition d'expressions droite et gauche ***********)

type expression_gauche =
	  Ima of ident * ident
	| Val of ident
	;;

type expression_droite = 
	  Exp_rel of expression_droite * operateur * expression_droite
	| Par_list of expression_droite list
	| Ran of expression_droite
	| Inv of expression_droite
	| Dom of expression_droite
	| Rel of expression_droite * type_relation * expression_droite
	| Tuple of expression_droite * expression_droite
	| Ens of expression_droite
	| Type_base of uml_type
	| Val_av of expression_droite
	| Ima2 of expression_droite * expression_droite
	| Ima3 of expression_droite * expression_droite
	| Op_bin of expression_droite * operateur * expression_droite
	| Op_un of operateur * expression_droite
	| Empty_set
	| If_exp_b of expression_droite * expression_droite * expression_droite
	| Def_set of ident list * expression_droite
	| Union_q of ident list * expression_droite * expression_droite
	| Inter_q of ident list * expression_droite * expression_droite
	| Sum_g of ident list * expression_droite * expression_droite
	| Prod_g of ident list * expression_droite * expression_droite
	| Forall_b of ident list * expression_droite * expression_droite
	| Exists_b of ident list * expression_droite * expression_droite
	;; 

(*********** definition des predicats ***********)

type predicat = 
	  Predicat of expression_droite
	| Predicat1 of expression_droite * elem_rel * expression_droite
	| Predicat2 of expression_droite * elem_rel * expression_droite * type_relation * expression_droite
	| Predicat3 of expression_droite * expression_droite
	| Qlq of ident list * predicat * predicat
	| OR of predicat * predicat
	| Predicat4 of string
	| EXT of ident list * predicat * predicat
	| AND of predicat * predicat
	;;
              
type invariant = Invariant of predicat list ;;

let unionI (Invariant a) (Invariant b) = Invariant (a@b) ;;

type uses = Uses of ident list ;;

type substitution = 
	  Sub of expression_gauche * expression_droite
	| Subst of expression_droite * expression_droite
	| Dev_tq of ident list * expression_droite
	| If of predicat * substitution  * substitution
	| SELECT of (predicat * substitution) * (predicat list * substitution) list
	| SKIP
	| Appel1 of ident * ident list
	| Parallel  of substitution list
	| Any_b of ident list * predicat list * substitution
	;;

type set = Set1 of ident
         | Set2 of expression_droite ;;

type sets = Sets of set list ;;

type includes = Includes of ident list ;;

type extendes = Extendes of ident list ;;

type def = 
	  Definition1 of expression_gauche * expression_droite
	| Definition2 of predicat ;;

type definition = Definition of def list ;;

type precond = Pre of predicat list ;;

type initialisation = Initialisation of substitution ;;

type promote = Promote of ident list ;;

type variables = Variables of ident list ;;

type operation = Oper of ident list * ident * ident list * precond * substitution ;;

type operations = Operation of operation list ;;

type machine = 
	Mache of ident * sets * uses * extendes * includes * promote * definition * variables
	* invariant * initialisation * operations
      | Refinement of ident * ident * sets * uses * extendes * includes * promote * definition * variables
	* invariant * initialisation * operations
	;;
        
let acceso u = 
	match u with
	  Mache(_,_,_,_,_,_,_,_,_,_,x)-> x
        | Refinement (_,_,_,_,_,_,_,_,_,_,_,x)-> x
	;;

let acces_nom u = 
	match u with
	  Mache(x,_,_,_,_,_,_,_,_,_,_)-> x
        | Refinement (x,_,_,_,_,_,_,_,_,_,_,_)-> x
	;;

let acces_inv u = 
	match u with
	  Mache(_,_,_,_,_,_,_,_,Invariant x,_,_)-> x
	| Refinement(_,_,_,_,_,_,_,_,_,Invariant x,_,_)-> x
	;;

let acces_opers u =
        match u with
	  Mache(_,_,_,_,_,_,_,_,_,_,Operation x) -> x
	| Refinement(_,_,_,_,_,_,_,_,_,_,_,Operation x) -> x
	;;

let acces_oper_id u =
        match u with Oper(_,Var ident,_,_,_) -> ident
	;;

let unionV (Variables a) (Variables b) =  (a@b) ;;	      

let rec def_ident u = Var u
and def_uses u = let u_cp = (List.map (String.capitalize) u) in Uses (List.map (def_ident) (u_cp))
and def_includes u = let u_cp = (List.map (String.capitalize) u) in Includes (List.map (def_ident) (u_cp))
and def_extendes u = Extendes (List.map (def_ident) (u))
and def_promote u = Promote (List.map (def_ident) (u))
and def_definition u = Definition []
and def_variables u = let u_lc = (List.map (String.lowercase) u) in Variables (List.map (def_ident) (u_lc))
and def_invariant u = Invariant u
and def_initialisation_empty x = 
	let rec empty_sub u = 
	match u with
	  [] -> []
	| v::w -> Sub ((Val (Var v)),Empty_set)::empty_sub w
	in
	Initialisation (Parallel (empty_sub x))
and def_operations u = 
	let def_op v = Oper([],Var v ,[],Pre [],SKIP)
	in
	Operation(List.map (def_op) (u))
;;

let new_machine = Mache(def_ident "Vide",
			Sets [],
			Uses [],
			Extendes [],
			Includes [],
			Promote [],
			Definition [],
			Variables [],
			Invariant [],
			Initialisation(Parallel []),
			Operation [])
;;
