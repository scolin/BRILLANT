(*** $Id$ ***)



(** {5 Syntaxe abstraite B }
@author
@version
@see
*)





(* DEFINITION DES TYPES *)

(** type générique d'un identificateur *)
type ident = Var of string ;;

(** définition des ensembles de base *)
type uml_type =
    SEQ of uml_type  (* suites d'éléments *)
  | SEQ1 of uml_type (* suites non vides *)
  | String           (* chaînes de caractères *)
  | Bool             (* booléens *)
  | Entier           (* entiers relatifs *)
  | Nat              (* entiers naturels implémentables *)
  | Nat1             (* entiers naturels non nuls implémentables *)
  | Nat2 of string   (* ??? *)
  | Var2 of string   (* ??? *)
  | POW of uml_type  (* sous-ensembles *)
  | POW1 of uml_type (* sous-ensembles non vides *)
;;



(*** Définition des relations ***)

(** définition des opérateurs utilisés dans la syntaxe des prédicats *)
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

(** caractérisation d'une relation *)
type type_relation =
    Relation    (* relation quelconque *)
  | Partial_fun (* fonction partielle *)
  | Partial_inj (* fct partielle injective *)
  | Partial_sur (* fct partielle surjective *)
  | Partial_bij (* fct partielle bijective *)
  | Function    (* application: fonction totale *)
  | Injection   (* application injective *)
  | Surjection  (* application surjective *)
  | Bijection   (* application bijective *)
;;



(*** Définition des opérateurs ***)

(** les différents opérateurs de la notation B *)
type operateur =
(* opérateurs arithmétiques *)
    Plus_b
  | Minus_b
  | Multiply_b
  | Divide_b

(* opérateurs relationnels *)
  | Equal_b
  | Sup_b
  | Low_b
  | Supequal_b
  | Lowequal_b
  | Different_b

(* opérateurs logiques *)
  | Not_b
  | And_b
  | Or_b
  | Implies_b

(* opérateurs ensemblistes *)
  | Card_b
  | Is_empty_b
  | Belong_b
  | Inclusion_b
  | Intersection_b
  | Union_b
  | Difference_b
  | Symmdiff_b        (* différence symétrique: (A union B) - (A inter B) *)

(* opérateurs sur les relations (fonctions) *)
  | Produit_cartesien (* produit cartésien *)
  | Closure           (* fermeture transitive et réflexive *)
  | Resdom            (* restriction de domaine *)
  | Antirestriction   (* anti-restriction de domaine: *)
                         (* on conserve les couples dont l'élément de gauche
			    n'appartient pas à un certain sous-ensemble du domaine *)
  | CoAntirestriction (* anti-restriction de co-domaine: *)
                         (* on conserve les couples dont l'élément de droite
			    n'appartient pas à un certain sous-ensemble du co-domaine *)
  | Surcharge         (* surcharge: *)
                         (* on conserve tous les couples de la relation écrasante,
			    plus les couples de la relation écrasée dont l'élément de
			    gauche n'appartient pas au domaine de la relation écrasante *)
  | Produit_direct    (* produit direct: *)
                         (* si R1:A<->B et R2:A<->C, alors R = R1><R2 est l'ensemble des
			    couples (a,(b,c)) tels que (a,b):R1 et (a,c):R2 *)
  | Produit_parallel  (* produit parallèle: *)
                         (* si R1:A<->B et R2:B<->C, alors R = R1||R2 est l'ensemble des
			    couples ((a,b1),(b2,c)) tels que (a,b2):R1 et (b1,c):R2 *)
  | Composition       (* composition en avant: f;g = g°f *)

(* opérateurs sur les suites *)
  | Count_b           (* nb d'occurrences d'un élément *)
  | First_b           (* premier élément *)
  | Last_b            (* dernier élément *)
  | At_b              (* i-ème élément *)
  | Append_b          (* ajout à la fin *)
  | Prepend_b         (* ajout en tête *)


(* ??? catégorie?  ??? *)
  | Addition          (* ??? différence avec Union_b ? ??? *)
  | Soustraction      (* ??? cf. Addition ??? *)
  | Vide              (* ??? *)
;;


    
(*** Définition d'expressions droite et gauche ***)

(** ??? expression située à gauche d'un opérateur ??? *)
type expression_gauche =
    Ima of ident * ident
  | Val of ident
;;

(** ??? expression située à droite d'un opérateur ??? *)
type expression_droite = 
(* expressions logiques *)
  | Forall_b of ident list * expression_droite * expression_droite        (* quantificateur universel *)
  | Exists_b of ident list * expression_droite * expression_droite        (* quantificateur existentiel *)
  | If_exp_b of expression_droite * expression_droite * expression_droite (* if then else *)
  | Rel of expression_droite * type_relation * expression_droite          (* ??? prédicat relationnel ??? *)

(* expressions ensemblistes *)
  | Empty_set (* l'ensemble vide *)
  | Tuple of expression_droite * expression_droite                (* maplet: couple d'éléments *)
  | Ens of expression_droite                                      (* ensemble d'éléments *)
  | Def_set of ident list * expression_droite                     (* ensemble défini en compréhension *)
  | Union_q of ident list * expression_droite * expression_droite (* union quantifiée *)
  | Inter_q of ident list * expression_droite * expression_droite (* intersection quantifiée *)

(* expressions sur les relations (fonctions) *)
  | Dom of expression_droite                                     (* domaine d'une relation *)
  | Ran of expression_droite                                     (* range: co-domaine *)
  | Inv of expression_droite                                     (* relation réciproque *)
  | Ima2 of expression_droite * expression_droite                (* image directe (d'une fonction) *)
  | Ima3 of expression_droite * expression_droite                (* image relationnelle *)
  | Exp_rel of expression_droite * operateur * expression_droite (* ??? expression entre 2 relations ??? *)

(* expressions d'objets mathématiques *)
  | Sum_g of ident list * expression_droite * expression_droite  (* produit quantifié *)
  | Prod_g of ident list * expression_droite * expression_droite (* produit quantifié d'entiers *)

(* expressions liées par un opérateur *)
  | Op_un of operateur * expression_droite                      (* opérateur unaire *)
  | Op_bin of expression_droite * operateur * expression_droite (* opérateur binaire *)

  | Type_base of uml_type (* type de base *)
  | Val_av of expression_droite (* valeur précédente d'une donnée *)
  | Par_list of expression_droite list (* ??? liste de paramètres ??? *)
;; 



(*** Définition des prédicats ***)

(** syntaxe d'un prédicat *)
type predicat =
    Predicat of expression_droite           (* prédicat simple *)
  | Predicat1 of                            (* prédicat avec opérateur *)
      expression_droite
      * elem_rel
      * expression_droite
  | Predicat2 of                            (* prédicat avec opérateur et relation (fonction) *)
      expression_droite
      * elem_rel
      * expression_droite
      * type_relation
      * expression_droite
  | Predicat3 of                            (* ??? *)
      expression_droite
      * expression_droite
  | Predicat4 of string                     (* ??? *)
  | Qlq of ident list * predicat * predicat (* quantificateur universel *)
  | EXT of ident list * predicat * predicat (* quantificateur existentiel *)
  | AND of predicat * predicat              (* conjonction *)
  | OR of predicat * predicat               (* disjonction *)
;;





(*** Définition des composants d'une machine B ***)

(** un INVARIANT est composé d'une liste de prédicats *)              
type invariant = Invariant of predicat list ;;

(** caractérisation des substitutions en B *)
type substitution = 
    Sub of expression_gauche * expression_droite       (* substitution simple *)
  | Subst of expression_droite * expression_droite     (* ??? différence avec Sub ??? *)
  | Dev_tq of ident list * expression_droite           (* devient tel que *)
  | If of predicat * substitution  * substitution      (* si prédicat vrai, alors subst1, sinon subst2 *)
  | SELECT of                                          (* substitution gardée *)
      (predicat * substitution)
      * (predicat list * substitution) list
  | SKIP                                               (* substitution sans effet *)
  | Appel1 of ident * ident list                       (* ??? *)
  | Parallel  of substitution list                     (* substitutions effectuées simultanément *)
  | Any_b of ident list * predicat list * substitution (* substitution de choix non borné *)
;;

(** définition d'un ensemble *)
type set =
    Set1 of ident
  | Set2 of expression_droite
;;

(** définition d'un alias *)
type def =
    Definition1 of expression_gauche * expression_droite
  | Definition2 of predicat
;;

(** la clause DEFINITIONS regroupe toutes les abréviations *)
type definition = Definition of def list ;;

(** une pré-condition d'une substitution porte sur une liste de prédicats *)
type precond = Pre of predicat list ;;

(** substitution d'initialisation *)
type initialisation = Initialisation of substitution ;;

(** la clause VARIABLES regroupe toutes les variables de la machine *)
type variables = Variables of ident list ;;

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

(** la clause OPERATIONS regroupe toutes les opérations relatives à la machine *)
type operations = Operation of operation list ;;



(*** Clauses d'architecture ***)

(** la clause USES stipule le
partage des données d'une machine incluse *)
type uses = Uses of ident list ;;

(** la clause SETS regroupe les
définitions des ensembles utilisés dans la machine *)
type sets = Sets of set list ;;

(** la clause INCLUDES stipule le
partage des données et des opérations d'une autre machine *)
type includes = Includes of ident list ;;

(** la clause EXTENDS énonce l'inclusion et la promotion
de toutes les opérations de la machine incluse *)
type extendes = Extendes of ident list ;;

(** avec la clause PROMOTES, la machine incluante s'approprie les opérations
de la machine incluse (pas de distinction avec ses propres opérations) *)
type promote = Promote of ident list ;;



(** définition d'une machine B *)
type machine =
    Mache of           (* soit une machine abstraite *)
      ident
      * sets
      * uses
      * extendes
      * includes
      * promote
      * definition
      * variables
      * invariant
      * initialisation
      * operations
  | Refinement of      (* soit un raffinement *)
      ident
      * ident
      * sets
      * uses
      * extendes
      * includes
      * promote
      * definition
      * variables
      * invariant
      * initialisation
      * operations
;;





(* DEFINITION DES FONCTIONS *)

(** valeur d'un identificateur
@return la chaîne de caractères correspondant au nom de cet identificateur *)
let devar (Var a) = a ;;

(** union de 2 clauses INVARIANT
@return un invariant contenant la fusion des 2 listes de prédicats *)
let unionI (Invariant a) (Invariant b) = Invariant (a@b) ;;

(** union de 2 clauses VARIABLES
@return la fusion des 2 listes d'identificateurs *)
let unionV (Variables a) (Variables b) =  (a@b) ;;	      



(*** Fonctions d'accès aux composants d'une machine B ***)

(** nom d'une machine
@return l'identificateur de la machine *)
let acces_nom u =
  match u with
      Mache(x,_,_,_,_,_,_,_,_,_,_)-> x
    | Refinement (x,_,_,_,_,_,_,_,_,_,_,_)-> x
;;

(** invariant d'une machine
@return la liste des prédicats composant l'invariant de la machine *)
let acces_inv u =
  match u with
      Mache(_,_,_,_,_,_,_,_,Invariant x,_,_)-> x
    | Refinement(_,_,_,_,_,_,_,_,_,Invariant x,_,_)-> x
;;

(** opérations d'une machine
@return la liste des opérations de la  machine *)
let acces_opers u =
  match u with
      Mache(_,_,_,_,_,_,_,_,_,_,Operation x) -> x
    | Refinement(_,_,_,_,_,_,_,_,_,_,_,Operation x) -> x
;;

(** opérations d'une machine
@return la clause OPERATIONS de la machine B *)
let acceso u =
  match u with
      Mache(_,_,_,_,_,_,_,_,_,_,x)-> x
    | Refinement (_,_,_,_,_,_,_,_,_,_,_,x)-> x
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
@return correspondant aux noms de u en majuscules *)
and def_uses u =
  let u_cp = (List.map String.capitalize u)
  in Uses (List.map def_ident u_cp)

(** création de la clause INCLUDES
@param u une liste de noms (chaînes de caractères)
@return une clause INCLUDES composée d'une liste d'identificateurs
@return correspondant aux noms de u en majuscules *)
and def_includes u =
  let u_cp = (List.map String.capitalize u)
  in Includes (List.map def_ident u_cp)

(** création de la clause EXTENDS
@param u une liste de noms (chaînes de caractères)
@return une clause EXTENDS composée d'une liste d'identificateurs
@return correspondant aux noms de u *)
and def_extendes u = Extendes (List.map def_ident u)

(** création de la clause PROMOTES
@param u une liste de noms (chaînes de caractères)
@return une clause PROMOTES composée d'une liste d'identificateurs
@return correspondant aux noms de u *)
and def_promote u = Promote (List.map def_ident u)

(** ??? création d'une clause DEFINITIONS vide (-> utilité ?) ??? *)
and def_definition u = Definition []

(** création de la clause VARIABLES
@param u une liste de noms (chaînes de caractères)
@return une clause VARIABLES composée d'une liste d'identificateurs
@return correspondant aux noms de u en minuscules *)
and def_variables u =
  let u_lc = (List.map String.lowercase u)
  in Variables (List.map def_ident u_lc)

(** création de l'INVARIANT
@param u une liste de prédicats
@return une clause INVARIANT composée de u *)
and def_invariant u = Invariant u

(** création de la substitution d'initialisation
@param u une liste de noms (chaînes de caractères)
@return dans la clause INITIALISATION renvoyée, on affecte en parallèle
@return à chaque variable la valeur ensemble vide, une variable étant
@return déterminée par l'identificateur d'un nom de la liste u *)
and def_initialisation_empty x =
  let rec empty_sub u =
    match u with
	[] -> []
      | v::w -> Sub ((Val (Var v)),Empty_set)::empty_sub w
  in Initialisation (Parallel (empty_sub x))

(** création des OPERATIONS
@param u une liste de noms (chaînes de caractères)
@return dans la clause OPERATIONS renvoyée, chaque opération est
@return désignée par l'identificateur d'un nom de la liste u
@return et est définie par une substitution sans effet (SKIP),
@return sans pré-condition, sans paramètre ni valeur de retour *)
and def_operations u = 
  let def_op v = Oper([],Var v ,[],Pre [],SKIP)
  in Operation(List.map def_op u)
;;

(* création d'une machine B vide *)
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

