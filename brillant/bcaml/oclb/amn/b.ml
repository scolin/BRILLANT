(*** $Id$ ***)



(** {5 Syntaxe abstraite B }
@author 
@version 
*)





(* DEFINITION DES TYPES *)

(** type générique d'un identificateur *)
type ident = Var of string ;;

type id = ident ;; (* !!! provisoire !!! *) (* blast.ml *)

type ids = id list ;; (* blast.ml *)

type head = id * ids ;; (* blast.ml *)

type instance = ident ;; (* !!! provisoire !!! *) (* blast.ml *)



(** définition des ensembles de base *)
type uml_type =
    Seq of uml_type     (* suites d'éléments *)
  | SeqOne of uml_type  (* suites non vides *)
  | ISeq of uml_type    (* suites injectives *)
  | ISeqOne of uml_type (* suites injectives non vides *)
  | Perm of uml_type    (* permutations (suites bijectives) *)
  | String              (* chaînes de caractères *)
  | Bool                (* booléens *)
  | Entier              (* entiers relatifs *)
  | Nat                 (* entiers naturels implémentables *)
  | Nat1                (* entiers naturels non nuls implémentables *)
  | Nat2 of string      (* ??? *)
  | Var2 of string      (* ??? *)
  | Pow of uml_type     (* sous-ensembles *)
  | PowOne of uml_type  (* sous-ensembles non vides *)
  | Fin of uml_type     (* sous-ensembles finis *)
  | FinOne of uml_type  (* sous-ensembles finis non vides *)
;;



(*** Définition des relations ***)

(** définition des opérateurs utilisés dans la syntaxe des prédicats *)
type elem_rel =
    Inclus
  | Inclus_ou_egal
  | Appartient
  | Different_rel
  | Est_def
  | Egal
  | Inferieur
  | No_appart
  | Intersection_rel
;;



(** caractérisation d'une relation *)
type type_relation =
    Relation    (* relation quelconque *)
  | PartialFunc (* fonction partielle *)
  | PartialInj  (* fct partielle injective *)
  | PartialSurj (* fct partielle surjective *)
  | PartialBij  (* fct partielle bijective *)
  | TotalFunc   (* application: fonction totale *)
  | TotalInj    (* application injective *)
  | TotalSurj   (* application surjective *)
  | TotalBij    (* application bijective *)
;;



(*** Définition des opérateurs ***)

(** les différents opérateurs de la notation B *)
type op =
(* opérateurs arithmétiques *)
    Plus
  | Minus
  | UMinus    (* moins unaire *)
  | Mul
  | Div
  | Mod       (* modulo *)
  | Puissance

(* opérateurs relationnels *)
  | Equal
  | NotEqual
  | Less
  | LessEqual
  | Greater
  | GreaterEqual

(* opérateurs logiques *)
  | Not
  | Or
  | And
  | Implies
  | Equiv

(* opérateurs ensemblistes *)
  | SubSet
  | NotSubSet
  | StrictSubSet
  | NotStrictSubSet
  | In
  | NotIn

  | Card
  | Is_empty
  | InterSets
  | UnionSets
  | Difference
  | Symmdiff          (* différence symétrique: (A union B) - (A inter B) *)

(* opérateurs sur les relations (fonctions) *)
  | Identity          (* relation identité *)
  | CartesianProd     (* produit cartésien *)
  | Closure           (* fermeture transitive et réflexive *)
  | ClosureOne        (* fermeture transitive *)
  | DomRestrict       (* restriction de domaine *)
  | RanRestrict       (* restriction de co-domaine *)
  | DomSubstract      (* anti-restriction de domaine: *)
                         (* on conserve les couples dont l'élément de gauche
			    n'appartient pas à un certain sous-ensemble du domaine *)
  | RanSubstract      (* anti-restriction de co-domaine: *)
                         (* on conserve les couples dont l'élément de droite
			    n'appartient pas à un certain sous-ensemble du co-domaine *)
  | OverRideFwd       (* surcharge: *)
                         (* on conserve tous les couples de la relation écrasante,
			    plus les couples de la relation écrasée dont l'élément de
			    gauche n'appartient pas au domaine de la relation écrasante *)
  | OverRideBck       (* OverRideBck(R1,R2) = OverRideFwd(R2,R1) *)
  | Produit_direct    (* produit direct: *)
                         (* si R1:A<->B et R2:A<->C, alors R = R1><R2 est l'ensemble des
			    couples (a,(b,c)) tels que (a,b):R1 et (a,c):R2 *)
  | Produit_parallel  (* produit parallèle: *)
                         (* si R1:A<->B et R2:B<->C, alors R = R1||R2 est l'ensemble des
			    couples ((a,b1),(b2,c)) tels que (a,b2):R1 et (b1,c):R2 *)
  | Composition       (* composition en avant: f;g = g°f *)
  | RelFnc            (* transformée en fonction *)
  | FncRel            (* transformée en relation *)
  | Prj1              (* Prj1(A,B) = ensemble des couples ((a,b),a) tels que a:A et b:B *)
  | Prj2              (* Prj2(A,B) = ensemble des couples ((a,b),b) tels que a:A et b:B *)

(* opérateurs sur les suites *)
  | Size              (* taille d'une suite *)
  | Count             (* nb d'occurrences d'un élément *)
  | Front             (* premier élément *)
  | Tail              (* queue d'une suite *)
  | Last              (* dernier élément *)
  | At                (* i-ème élément *)
  | AppendSeq         (* ajout à la fin *)
  | PrependSeq        (* ajout en tête *)
  | PrefixSeq         (* garder la partie suivante de la suite *)
  | SuffixSeq         (* laisser tomber la partie suivante *)
  | ConcatSeq         (* concaténation de suites *)
  | Rev               (* retournement d'une suite *)

(* opérateurs sur les arbres *)
  | Tree
  | Btree
  | Left
  | Right
  | Top
  | Sons
  | Prefix
  | Infix
  | Postfix
  | SizeT
  | Rank
  | Father
  | SubTree
  | Arity

(* ??? catégorie?  ??? *)
  | Addition          (* ??? différence avec Union ? ??? *)
  | Soustraction      (* ??? cf. Addition ??? *)
  | Vide              (* ??? *)
;;

(*
type op1 = (* !!! blast.ml: opérateurs restants pour expressions unaires !!! *)
  | Cod 
  | Min
  | Max
  | UnionGen
  | InterGen
  | Conc
  | Mirror
  | Bool
  | Pred
  | Succ
;;
*)

(*
type op2 = (* !!! blast.ml: opérateurs restants pour expressions binaires !!! *)
  | NatSetRange
  | SetMinus
  | RelProd
  | ParallelComp
  | Image
;;
*)



(*** Définition d'expressions droite et gauche ***)

(** ??? expression située à gauche d'un opérateur ??? *)
type expr_left =
    Ima of ident * ident
  | Val of ident
;;

(** ??? expression située à droite d'un opérateur ??? *)
type expr_right = 
(* expressions logiques *)
  | Forall of ident list * expr_right * expr_right (* quantificateur universel *)
  | Exists of ident list * expr_right * expr_right (* quantificateur existentiel *)
  | If_exp of expr_right * expr_right * expr_right (* if then else *)
  | Rel of expr_right * type_relation * expr_right (* ??? prédicat relationnel ??? *)

(* expressions ensemblistes *)
  | Empty_set (* l'ensemble vide *)
  | Tuple of expr_right * expr_right                (* maplet: couple d'éléments *)
  | Ens of expr_right                               (* ensemble d'éléments *)
  | Def_set of ident list * expr_right              (* ensemble défini en compréhension *)
  | Union_q of ident list * expr_right * expr_right (* union quantifiée *)
  | Inter_q of ident list * expr_right * expr_right (* intersection quantifiée *)

(* expressions sur les relations (fonctions) *)
  | Dom of expr_right                       (* domaine d'une relation *)
  | Ran of expr_right                       (* range: co-domaine *)
  | Tilde of expr_right                     (* relation réciproque *)
  | Ima2 of expr_right * expr_right         (* image directe (d'une fonction) *)
  | Ima3 of expr_right * expr_right         (* image relationnelle *)
  | Exp_rel of expr_right * op * expr_right (* ??? expression entre 2 relations ??? *)

(* expressions d'objets mathématiques *)
  | Sum_g of ident list * expr_right * expr_right  (* produit quantifié *)
  | Prod_g of ident list * expr_right * expr_right (* produit quantifié d'entiers *)

(* expressions liées par un opérateur *)
  | Op_un of op * expr_right               (* opérateur unaire *)
  | Op_bin of expr_right * op * expr_right (* opérateur binaire *)

  | Type_base of uml_type (* type de base *)
  | Val_av of expr_right        (* valeur précédente d'une donnée *)
  | Par_list of expr_right list (* ??? liste de paramètres ??? *)
;; 



(*** Définition des prédicats ***)

(** syntaxe d'un prédicat *)
type predicate =
    Predicat of expr_right                    (* prédicat simple *)
  | Predicat1 of                              (* prédicat avec opérateur *)
      expr_right
      * elem_rel
      * expr_right
  | Predicat2 of                              (* prédicat avec opérateur et relation (fonction) *)
      expr_right
      * elem_rel
      * expr_right
      * type_relation
      * expr_right
  | Predicat3 of                              (* ??? *)
      expr_right
      * expr_right
  | Predicat4 of string                       (* ??? *)
  | Qlq of ident list * predicate * predicate (* quantificateur universel *)
  | EXT of ident list * predicate * predicate (* quantificateur existentiel *)
  | AND of predicate * predicate              (* conjonction *)
  | OR of predicate * predicate               (* disjonction *)
;;





(*** Définition des composants d'une machine B ***)

(*
(** un INVARIANT est composé d'une liste de prédicats *)
type invariant = Invariant of predicate list ;;
*)

(** caractérisation des substitutions en B *)
type substitution = 
    Sub of expr_left * expr_right                     (* substitution simple *)
  | Subst of expr_right * expr_right                  (* ??? différence avec Sub ??? *)
  | Dev_tq of ident list * expr_right                 (* devient tel que *)
  | If of predicate * substitution  * substitution    (* si prédicat vrai, alors subst1, sinon subst2 *)
  | SELECT of                                         (* substitution gardée *)
      (predicate * substitution)
      * (predicate list * substitution) list
  | SKIP                                              (* substitution sans effet *)
  | Appel1 of ident * ident list                      (* ??? *)
  | Parallel  of substitution list                    (* substitutions effectuées simultanément *)
  | Any of ident list * predicate list * substitution (* substitution de choix non borné *)
;;

type event = id * ids * substitution ;; (* blast.ml *)


(** définition d'un ensemble *)
type set =
    Set1 of ident
  | Set2 of expr_right
;;

(** définition d'un alias *)
type def =
    Definition1 of expr_left * expr_right
  | Definition2 of predicate
;;

(*
(** la clause DEFINITIONS regroupe toutes les abréviations *)
type definitions = Definitions of def list ;;
*)

(** une pré-condition d'une substitution porte sur une liste de prédicats *)
type precond = Pre of predicate list ;;

(*
(** substitution d'initialisation *)
type initialisation = Initialisation of substitution ;;
*)

(*
(** la clause VARIABLES regroupe toutes les variables de la machine *)
type variables = Variables of ident list ;;
*)

(** une opération est définie par :
- un identificateur
- une liste de paramètres
- une liste de valeurs de retour
- une pré-condition
- une substitution *)
type operation = Oper of
  ident list     (* ??? valeurs de retour ??? *)
  * ident
  * ident list   (* ??? paramètres ??? *)
  * precond
  * substitution ;;

(*
(** la clause OPERATIONS regroupe toutes les opérations relatives à la machine *)
type operations = Operations of operation list ;;
*)


(*** Clauses d'architecture ***)

(*
(** la clause USES stipule le
partage des données d'une machine incluse *)
type uses = Uses of ident list ;;
*)

(*
(** la clause SETS regroupe les
définitions des ensembles utilisés dans la machine *)
type sets = Sets of set list ;;
*)

(*
(** la clause INCLUDES stipule le
partage des données et des opérations d'une autre machine *)
type includes = Includes of ident list ;;
*)

(*
(** la clause EXTENDS énonce l'inclusion et la promotion
de toutes les opérations de la machine incluse *)
type extends = Extends of ident list ;;
*)

(*
(** avec la clause PROMOTES, la machine incluante s'approprie les opérations
de la machine incluse (pas de distinction avec ses propres opérations) *)
type promotes = Promotes of ident list ;;
*)


(** définition générale d'une clause (blast.ml) *)
type clause = 
  | Definitions of def list
  | Constraints of predicate
  | Invariant of predicate list      (* !!! différent de blast.ml !!! *)
  | Variant of expr_right            (* !!! différent de blast.ml !!! *)
  | Sets of set list
  | Initialisation of substitution
  | ConstantsConcrete of ids
  | ConstantsAbstract of ids
  | ConstantsHidden of ids
  | Properties of predicate
  | Values of (id * expr_right) list (* !!!différent de blast.ml !!! *)
  | VariablesConcrete of ids
  | VariablesAbstract of ids         (* !!! remplace la clause VARIABLES !!! *)
  | VariablesHidden of ids
  | Promotes of ids
  | Assertions of predicate list
  | Operations of operation list
  | Events of event list
  | Sees of ids
  | Uses of ids
  | Extends of instance list
  | Includes of instance list
  | Imports of instance list
;;


(** définition d'une machine B *)
type amn =
(*
    Machine of
      ident
      * sets
      * uses
      * extends
      * includes
      * promotes
      * definitions
      * variables
      * invariant
      * initialisation
      * operations
  | Refinement of
      ident
      * ident
      * sets
      * uses
      * extends
      * includes
      * promotes
      * definitions
      * variables
      * invariant
      * initialisation
      * operations
*)
  | Machine of         (* soit une machine abstraite *)
      head
      * clause list
  | Refinement of      (* soit un raffinement *)
      head
      * id
      * clause list
  | Implementation of  (* dernière étape du raffinement *) (* blast.ml *)
      head
      * id
      * clause list
  | EmptyTree          (* blast.ml *)
;;





(* DEFINITION DES FONCTIONS *)

(** valeur d'un identificateur
@return la chaîne de caractères correspondant au nom de cet identificateur *)
let devar (Var a) = a ;;

(** union de 2 clauses INVARIANT
@return un invariant contenant la fusion des 2 listes de prédicats *)
let unionI x y =
  match (x,y) with
      (Invariant a, Invariant b) -> Invariant (a@b)
    | _ -> failwith "unionI()"
;;

(** union de 2 clauses VARIABLES
@return la fusion des 2 listes d'identificateurs *)
let unionV x y =
  match (x,y) with
      (VariablesAbstract a, VariablesAbstract b) ->  a@b
    | _ -> failwith "unionV()"
;;	      



(*** Fonctions d'accès aux composants d'une machine B ***)

(** nom d'une machine
@return l'identificateur de la machine *)
let acces_nom u =
  match u with
      Machine ((x, _), _) -> x
    | Refinement ((x, _), _, _) -> x
    | _ -> failwith "acces_nom()"
;;

(** renvoie la liste des ensembles d'une  liste de clauses 
(on suppose que la clause SETS n'apparaît qu'une seule fois) *)
let rec cl_sets l =
  match l with
    | [] -> []
    | (Sets x)::t -> x
    | _::t -> cl_sets t

(** renvoie la liste des identificateurs de la clause USES 
(on suppose que la clause USES n'apparaît qu'une seule fois) *)
and cl_uses l =
  match l with
    | [] -> []
    | (Uses x)::t -> x
    | _::t -> cl_uses t

(** renvoie la liste des instances de la clause EXTENDS 
(on suppose que la clause EXTENDS n'apparaît qu'une seule fois) *)
and cl_extends l =
  match l with
    | [] -> []
    | (Extends x)::t -> x
    | _::t -> cl_extends t

(** renvoie la liste des instances de la clause INCLUDES 
(on suppose que la clause INCLUDES n'apparaît qu'une seule fois) *)
and cl_includes l =
  match l with
    | [] -> []
    | (Includes x)::t -> x
    | _::t -> cl_includes t

(** renvoie la liste des identificateurs de la clause PROMOTES 
(on suppose que la clause PROMOTES n'apparaît qu'une seule fois) *)
and cl_promotes l =
  match l with
    | [] -> []
    | (Promotes x)::t -> x
    | _::t -> cl_promotes t

(** renvoie la liste des définitions d'une  liste de clauses 
(on suppose que la clause DEFINITIONS n'apparaît qu'une seule fois) *)
and cl_definitions l =
  match l with
    | [] -> []
    | (Definitions x)::t -> x
    | _::t -> cl_definitions t

(** renvoie la liste des identificateurs des variables abstraites 
(on suppose que la clause VARIABLES n'apparaît qu'une seule fois) *)
and cl_variables l =
  match l with
    | [] -> []
    | (VariablesAbstract x)::t -> x
    | _::t -> cl_variables t

(** renvoie la liste des invariants d'une  liste de clauses 
(on suppose que la clause INVARIANT n'apparaît qu'une seule fois) *)
and cl_invariant l =
  match l with
    | [] -> []
    | (Invariant x)::t -> x
    | _::t -> cl_invariant t

(** renvoie la substitution d'initialisation d'une  liste de clauses 
(on suppose que la clause INITIALISATION n'apparaît qu'une seule fois) *)
and cl_initialisation l =
  match l with
    | [] -> Parallel []
    | (Initialisation x)::t -> x
    | _::t -> cl_initialisation t

(** renvoie la liste des opérations d'une  liste de clauses 
(on suppose que la clause OPERATIONS n'apparaît qu'une seule fois) *)
and cl_operations l =
  match l with
    | [] -> []
    | (Operations x)::t -> x
    | _::t -> cl_operations t
;;



(** invariant d'une machine
@return la liste des prédicats composant l'invariant de la machine *)
let acces_inv u =
  match u with
      Machine (_, clauses) -> cl_invariant clauses
    | Refinement (_, _, clauses)-> cl_invariant clauses
    | _ -> failwith "acces_inv()"
;;

(** opérations d'une machine
@return la liste des opérations de la  machine *)
let acces_opers u =
  match u with
      Machine (_, clauses) -> cl_operations clauses
    | Refinement (_, _, clauses) -> cl_operations clauses
    | _ -> failwith "acces_opers"
;;

(** opérations d'une machine
@return la clause OPERATIONS de la machine B *)
let acceso u =
  (** renvoie la clause OPERATIONS d'une liste de clauses 
    (on suppose que la clause OPERATIONS n'apparaît qu'une seule fois) *)
  let rec cl_oper clauses =
    match clauses with
      | [] -> Operations []
      | (Operations x as h)::t -> h
      | _::t -> cl_oper t
  in
    match u with
	Machine (_, clauses)-> cl_oper clauses
      | Refinement (_, _, clauses)-> cl_oper clauses
      | _ -> failwith "acceso()"
;;

(** nom d'une opération
@return la valeur de l'identificateur d'une opération *)
let acces_oper_id (Oper(_,Var ident,_,_,_)) = ident ;;




(*** Fonctions de création de composants d'une machine B ***)

(** création d'un identificateur
@param u une chaîne de caractères 
@return l'identificateur de nom u *)
let rec def_ident u = Var u

(** création de la clause USES
@param u une liste de noms (chaînes de caractères)
@return une clause USES composée d'une liste d'identificateurs
        correspondant aux noms de u en majuscules *)
and def_uses u =
  let u_cp = (List.map String.capitalize u)
  in Uses (List.map def_ident u_cp)

(** création de la clause INCLUDES
@param u une liste de noms (chaînes de caractères)
@return une clause INCLUDES composée d'une liste d'identificateurs
        correspondant aux noms de u en majuscules *)
and def_includes u =
  let u_cp = (List.map String.capitalize u)
  in Includes (List.map def_ident u_cp)

(** création de la clause EXTENDS
@param u une liste de noms (chaînes de caractères)
@return une clause EXTENDS composée d'une liste d'identificateurs
        correspondant aux noms de u *)
and def_extends u = Extends (List.map def_ident u)

(** création de la clause PROMOTES
@param u une liste de noms (chaînes de caractères)
@return une clause PROMOTES composée d'une liste d'identificateurs
        correspondant aux noms de u *)
and def_promotes u = Promotes (List.map def_ident u)

(** ??? création d'une clause DEFINITIONS vide (-> utilité ?) ??? *)
and def_definitions u = Definitions []

(** création de la clause VARIABLES
@param u une liste de noms (chaînes de caractères)
@return une clause VARIABLES composée d'une liste d'identificateurs
        correspondant aux noms de u en minuscules *)
and def_variables u =
  let u_lc = (List.map String.lowercase u)
  in VariablesAbstract (List.map def_ident u_lc)

(** création de l'INVARIANT
@param u une liste de prédicats
@return une clause INVARIANT composée de u *)
and def_invariant u = Invariant u

(** création de la substitution d'initialisation
@param u une liste de noms (chaînes de caractères)
@return dans la clause INITIALISATION renvoyée, on affecte en parallèle
        à chaque variable la valeur ensemble vide, une variable étant
        déterminée par l'identificateur d'un nom de la liste u *)
and def_initialisation_empty x =
  let rec empty_sub u =
    match u with
	[] -> []
      | v::w -> Sub ((Val (Var v)),Empty_set)::empty_sub w
  in Initialisation (Parallel (empty_sub x))

(** création des OPERATIONS
@param u une liste de noms (chaînes de caractères)
@return dans la clause OPERATIONS renvoyée, chaque opération est
        désignée par l'identificateur d'un nom de la liste u
        et est définie par une substitution sans effet (SKIP),
        sans pré-condition, sans paramètre ni valeur de retour *)
and def_operations u = 
  let def_op v = Oper([],Var v ,[],Pre [],SKIP)
  in Operations(List.map def_op u)
;;

(** création d'une machine B vide *)
let new_machine =
  Machine (
    (def_ident "Vide", []),
    [ Sets []; Uses []; Extends []; Includes []; Promotes [];
      Definitions []; VariablesAbstract []; Invariant [];
      Initialisation(Parallel []); Operations [] ] )
;;

