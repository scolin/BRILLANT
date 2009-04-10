(*** $Id$ ***)

(** {5 Description du modèle UML }
@author 
@version 
*)



(** {1 DEFINITION DES TYPES } *)

(** {3 Types liés au modèle UML } *)

(** modèle UML, au sens d'un diagramme de classes *)
type model = Model of
  ( name
    * uml_class list
    * association list )

(** classe d'un diagramme UML *)
and uml_class = Class of
  ( name
    * multiplicity
    * association list
    * inheritance list
    * attribute list
    * operation list
    * ocl_constraint list
    * state_machine list )

(** association de classes *)
and association = Association of
  ( name
    * role list )


(** {3 Types liés au concept de classe } *)

(** une classe B hérite d'une classe A ssi A est une généralisation de B *)
and inheritance = Generalization of parent

(** indique la classe de laquelle on hérite *)
and parent = Parent of name

(** attribut d'une classe *)
and attribute = Attribute of
  ( name
    * multiplicity
    * attribute_type
    * initial_value )

(** type d'un attribut *)
and attribute_type =
    Striing
  | Char
  | Integer
  | Real
  | Boolean
  | Undefined
  | Att_type of string

(** valeur initiale d'un attribut *)
and initial_value = string

(** opération d'une classe *)
and operation = Operation of
  ( name
    * parameter list
    * parameter list )

(** un paramètre est défini par son nom et son type *)
and parameter = Parameter of (name * attribute_type)

(** contrainte OCL *)
and ocl_constraint = string


(** {3 Types liés au concept d'association } *)

(** caractéristiques d'une extrémité d'association  *)
and role = Role of
  ( name
    * aggregation
    * multiplicity
    * role_type )

(** type d'association, caractérisant une extrémité d'association *)
and aggregation =
    Aggregate
  | Composite
  | Ass_end

(** type d'un rôle (classe associée à ce rôle) *)
and role_type = Role_type of name


(** {3 Types liés au concept d'automate à états-transitions } *)

(** diagramme d'états-transitions d'une classe *)
and state_machine = State_machine of
  ( name
    * state list
    * transition list )

(** caractérisation d'un état de l'automate *)
and state =
    Simplestate of name
  | Pseudostate of name
  | Finalstate of name

(** transition entre 2 états de l'automate *)
and transition = Transition of
  ( name
    * source
    * target
    * event
    * guard
    * action )

(** état de départ d'une transition *)
and source = Source of state

(** état d'arrivée d'une transition *)
and target = Target of state

(** événement d'une transition (stimulus) *)
and event = string

(** condition de déclenchement d'une transition *)
and guard = string

(** opération accompagnant le déclenchement d'une transition *)
and action = string


(** {3 Types communs à tous les concepts } *)

and name = string

(** on définit la multiplicité comme un intervalle de valeurs possibles,
avec la convention: 0..* pour désigner n'importe qu'elle valeur *)
and multiplicity = Multiplicity of range

(** un intervalle est composé d'une borne inférieure et d'un borne supérieure *)
and range = Range of (lower * upper)

(** borne inférieure d'un intervalle *)
and lower = string

(** borne supérieure d'un intervalle *)
and upper = string



(** {1 DEFINITION DES FONCTIONS } *)

(** fonction destinée à s'assurer qu'un identificateur a au moins 2 caractères
@param a une chaîne de caractères
@return aa si a fait 1 caractère, a sinon  *)
val rename : string -> string


(** {3 Fonctions qui renvoient le nom d'un objet } *)

(** renvoie le nom de la classe
@return le nom de la classe *)
val class_name : uml_class -> name

(** renvoie le nom de l'association
@return le nom de l'association *)
val assoc_name : association -> name

(** renvoie le nom de l'attribut
@return le nom de l'attribut *)
val attr_name : attribute -> name


(** {3 Fonctions qui cherchent un objet à partir de son nom } *)

(** cherche une classe dans un modèle UML
@param Model(a,b,c) un diagramme de classes
@param d un nom de classe 
@return la classe de nom d, si elle fait partie du diagramme de classes,
        ou une 'classe vide', sinon *)
val get_class : model * name -> uml_class

(** cherche une association dans un modèle UML
@param Model(a,b,c) un diagramme de classes
@param d un nom
@return l'association référencée par d (d désignant le nom, un rôle
        ou une classe de l'association), si elle fait partie du modèle,
        ou une 'association vide', sinon *)
val get_assoc : model * name -> association

(** cherche les caractéristiques d'une association dans une liste d'associations
@param a un nom
@param b une liste d'associations
@return si une association référencée par le nom a appartient à la liste :
        la fonction renvoit un couple composé de l'identificateur de l'association
        et de la multiplicité associée à cet identificateur, avec les règles suivantes :
        - si a est un nom de rôle, on garde ce nom comme identificateur
        - si a est un nom de classe, on prend comme identificateur 
          -- soit le nom de l'association, pour aller dans le sens rôle n°1 vers rôle n°2
          -- soit le nom de l'association + tilde (fct réciproque en B), pour aller dans l'autre sens
        - sinon, la fonction renvoit un couple ('association vide','multiplicité vide') *)
val find_assoc : name * association list -> name * multiplicity

(** cherche un attribut dans une liste d'attributs
@param a un nom d'attribut
@param b une liste d'attributs
@return l'attribut de nom a, s'il appartient à la liste b,
        ou un 'attribut vide', sinon *)
val find_attrib1 : name * attribute list -> attribute

(** cherche un attribut dans une liste de classes
@param a un nom d'attribut
@param b une liste de classes
@return l'attribut de nom a, s'il fait partie de l'une des classes de la liste b,
        ou un 'attribut vide', sinon *)
val find_attrib2 : name * uml_class list -> attribute


(** {3 Fonctions qui ajoutent un objet } *)

(** ajoute une classe à un modèle UML *)
val set_class : model * uml_class -> model

(** ajoute une association à un modèle UML *)
val set_assoc : model * association -> model

(** ajoute un attribut à une classe *)
val set_attrib : attribute list * uml_class -> uml_class

(** ajoute une opération à une classe *)
val set_oper : operation list * uml_class -> uml_class

(** introduit/modifie une classe
@param a une liste de classes
@param b une classe
@return si la liste a possède une classe de même nom,
        ses propriétés sont remplacées par celles de b,
        sinon, b est ajoutée à la liste a *)
val replace_class : uml_class list * uml_class -> uml_class list

(** introduit/modifie une association
@param a une liste d'associations
@param b une association
@return si la liste a possède une association de même nom,
        ses propriétés sont remplacées par celles de b,
        sinon, b est ajoutée à la liste a *)
val replace_assoc : association list * association -> association list


(** {3 Fonctions qui créent un nouvel objet } *)

(** ajoute une 'classe vide' à un modèle UML
@param a le nom de la nouvelle classe
@param b le modèle UML *)
val new_class : name * model -> model

(** renvoie un attribut
@param a nom de l'attribut à créer
@param b la cardinalité min de l'attribut
@param c la cardinalité max
@param d le type de l'attribut *)
val new_attrib : name * lower * upper * string -> attribute

