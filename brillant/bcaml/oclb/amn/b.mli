(*** $Id$ ***)

(** {5 Syntaxe abstraite B }
@author 
@version 
*)



(** {1 DEFINITION DES TYPES } *)

(** type générique d'un identificateur *)
type ident = Var of string

(** !!! provisoire !!! *) (* blast.ml *)
and id = ident

(** !!! provisoire !!! *) (* blast.ml *)
and ids = id list

(** !!! provisoire !!! *) (* blast.ml *)
and head = id * ids

(** !!! provisoire !!! *) (* blast.ml *)
and instance = ident


(** définition des ensembles de base *)
and uml_type =
    SEQ of uml_type
  | SEQ1 of uml_type
  | String
  | Bool
  | Entier
  | Nat
  | Nat1
  | Nat2 of string
  | Var2 of string
  | POW of uml_type
  | POW1 of uml_type


(** {3 Définition des relations } *)

(** définition des opérateurs utilisés dans la syntaxe des prédicats *)
and elem_rel =
    Inclus
  | Inclus_ou_egal
  | Appartient
  | Different_rel
  | Est_def
  | Egal
  | Inferieur
  | No_appart
  | Intersection_rel

(** caractérisation d'une relation *)
and type_relation =
    Relation
  | Partial_fun
  | Partial_inj
  | Partial_sur
  | Partial_bij
  | Function
  | Injection
  | Surjection
  | Bijection


(** {3 Définition des opérateurs } *)

(** les différents opérateurs de la notation B *)
and op =
    Plus
  | Minus
  | Multiply
  | Divide
  | Equal
  | Sup
  | Low
  | Supequal
  | Lowequal
  | Different
  | Not
  | And
  | Or
  | Implies
  | Card
  | Is_empty
  | Belong
  | Inclusion
  | Intersection
  | Union
  | Difference
  | Symmdiff
  | Produit_cartesien
  | Closure
  | Resdom
  | Antirestriction
  | CoAntirestriction
  | Surcharge
  | Produit_direct
  | Produit_parallel
  | Composition
  | Count
  | First
  | Last
  | At
  | Append
  | Prepend
  | Addition
  | Soustraction
  | Vide


(** {3 Définition d'expressions droite et gauche } *)

(** ??? expression située à gauche d'un opérateur ??? *)
and expr_left = Ima of ident * ident | Val of ident

(** ??? expression située à droite d'un opérateur ??? *)
and expr_right =
    Forall of ident list * expr_right * expr_right
  | Exists of ident list * expr_right * expr_right
  | If_exp of expr_right * expr_right * expr_right
  | Rel of expr_right * type_relation * expr_right
  | Empty_set
  | Tuple of expr_right * expr_right
  | Ens of expr_right
  | Def_set of ident list * expr_right
  | Union_q of ident list * expr_right * expr_right
  | Inter_q of ident list * expr_right * expr_right
  | Dom of expr_right
  | Ran of expr_right
  | Inv of expr_right
  | Ima2 of expr_right * expr_right
  | Ima3 of expr_right * expr_right
  | Exp_rel of expr_right * op * expr_right
  | Sum_g of ident list * expr_right * expr_right
  | Prod_g of ident list * expr_right * expr_right
  | Op_un of op * expr_right
  | Op_bin of expr_right * op * expr_right
  | Type_base of uml_type
  | Val_av of expr_right
  | Par_list of expr_right list


(** {3 Définition des prédicats } *)

(** syntaxe d'un prédicat *)
and predicate =
    Predicat of expr_right
  | Predicat1 of expr_right * elem_rel * expr_right
  | Predicat2 of expr_right * elem_rel * expr_right * type_relation *
      expr_right
  | Predicat3 of expr_right * expr_right
  | Predicat4 of string
  | Qlq of ident list * predicate * predicate
  | EXT of ident list * predicate * predicate
  | AND of predicate * predicate
  | OR of predicate * predicate



(** {3 Définition des composants d'une machine B } *)

(** un INVARIANT est composé d'une liste de prédicats *)
and invariant = Invariant of predicate list

(** caractérisation des substitutions en B *)
and substitution =
    Sub of expr_left * expr_right
  | Subst of expr_right * expr_right
  | Dev_tq of ident list * expr_right
  | If of predicate * substitution * substitution
  | SELECT of (predicate * substitution) *
      (predicate list * substitution) list
  | SKIP
  | Appel1 of ident * ident list
  | Parallel of substitution list
  | Any of ident list * predicate list * substitution

(** définition d'un ensemble *)
and set = Set1 of ident | Set2 of expr_right

(** définition d'un alias *)
and def = Definition1 of expr_left * expr_right | Definition2 of predicate

(** la clause DEFINITIONS regroupe toutes les abréviations *)
and definitions = Definitions of def list

(** une pré-condition d'une substitution porte sur une liste de prédicats *)
and precond = Pre of predicate list

(** substitution d'initialisation *)
and initialisation = Initialisation of substitution

(** la clause VARIABLES regroupe toutes les variables de la machine *)
and variables = Variables of ident list

(** une opération est définie par :
- un identificateur
- une liste de paramètres
- une liste de valeurs de retour
- une pré-condition
- une substitution *)
and operation =
    Oper of ident list * ident * ident list * precond * substitution

(** la clause OPERATIONS regroupe toutes les opérations relatives à la machine *)
and operations = Operations of operation list


(** {3 Clauses d'architecture } *)

(** la clause USES stipule le
partage des données d'une machine incluse *)
and uses = Uses of ident list

(** la clause SETS regroupe les
définitions des ensembles utilisés dans la machine *)
and sets = Sets of set list

(** la clause INCLUDES stipule le
partage des données et des opérations d'une autre machine *)
and includes = Includes of ident list

(** la clause EXTENDS énonce l'inclusion et la promotion
de toutes les opérations de la machine incluse *)
and extends = Extends of ident list

(** avec la clause PROMOTES, la machine incluante s'approprie les opérations
de la machine incluse (pas de distinction avec ses propres opérations) *)
and promotes = Promotes of ident list

(** définition d'une machine B *)
and amn =
    Machine of ident * sets * uses * extends * includes * promotes *
      definitions * variables * invariant * initialisation * operations
  | Refinement of ident * ident * sets * uses * extends * includes *
      promotes * definitions * variables * invariant * initialisation *
      operations
  | EmptyTree





(** {1 DEFINITION DES FONCTIONS } *)

(** valeur d'un identificateur
@return la chaîne de caractères correspondant au nom de cet identificateur *)
val devar : ident -> string

(** union de 2 clauses INVARIANT
@return un invariant contenant la fusion des 2 listes de prédicats *)
val unionI : invariant -> invariant -> invariant

(** union de 2 clauses VARIABLES
@return la fusion des 2 listes d'identificateurs *)
val unionV : variables -> variables -> ident list


(** {3 Fonctions d'accès aux composants d'une machine B } *)

(** nom d'une machine
@return l'identificateur de la machine *)
val acces_nom : amn -> ident

(** invariant d'une machine
@return la liste des prédicats composant l'invariant de la machine *)
val acces_inv : amn -> predicate list

(** opérations d'une machine
@return la liste des opérations de la  machine *)
val acces_opers : amn -> operation list

(** opérations d'une machine
@return la clause OPERATIONS de la machine B *)
val acceso : amn -> operations

(** nom d'une opération
@return la valeur de l'identificateur d'une opération *)
val acces_oper_id : operation -> string


(** {3 Fonctions de création de composants d'une machine B } *)

(** création d'un identificateur
@param u une chaîne de caractères 
@return l'identificateur de nom u *)
val def_ident : string -> ident

(** création de la clause USES
@param u une liste de noms (chaînes de caractères)
@return une clause USES composée d'une liste d'identificateurs
        correspondant aux noms de u en majuscules *)
val def_uses : string list -> uses

(** création de la clause INCLUDES
@param u une liste de noms (chaînes de caractères)
@return une clause INCLUDES composée d'une liste d'identificateurs
        correspondant aux noms de u en majuscules *)
val def_includes : string list -> includes

(** création de la clause EXTENDS
@param u une liste de noms (chaînes de caractères)
@return une clause EXTENDS composée d'une liste d'identificateurs
        correspondant aux noms de u *)
val def_extends : string list -> extends

(** création de la clause PROMOTES
@param u une liste de noms (chaînes de caractères)
@return une clause PROMOTES composée d'une liste d'identificateurs
        correspondant aux noms de u *)
val def_promotes : string list -> promotes

(** ??? création d'une clause DEFINITIONS vide (-> utilité ?) ??? *)
val def_definitions : 'a -> definitions

(** création de la clause VARIABLES
@param u une liste de noms (chaînes de caractères)
@return une clause VARIABLES composée d'une liste d'identificateurs
        correspondant aux noms de u en minuscules *)
val def_variables : string list -> variables

(** création de l'INVARIANT
@param u une liste de prédicats
@return une clause INVARIANT composée de u *)
val def_invariant : predicate list -> invariant

(** création de la substitution d'initialisation
@param u une liste de noms (chaînes de caractères)
@return dans la clause INITIALISATION renvoyée, on affecte en parallèle
        à chaque variable la valeur ensemble vide, une variable étant
        déterminée par l'identificateur d'un nom de la liste u *)
val def_initialisation_empty : string list -> initialisation

(** création des OPERATIONS
@param u une liste de noms (chaînes de caractères)
@return dans la clause OPERATIONS renvoyée, chaque opération est
        désignée par l'identificateur d'un nom de la liste u
        et est définie par une substitution sans effet (SKIP),
        sans pré-condition, sans paramètre ni valeur de retour *)
val def_operations : string list -> operations

(** création d'une machine B vide *)
val new_machine : amn

