(*** $Id$ ***)



(** {5 Traduction du modèle UML en machines B }
@author 
@version 
*)





(*** Fonctions auxiliaires ***)

(** met une chaîne de caractères en majuscules *)
val uc : string -> string

(** met une chaîne de caractères en minuscules *)
val lc : string -> string

(** met en majuscule la première lettre d'un mot *)
val cp : string -> string

(** met en minuscule la première lettre d'un mot *)
val ucp : string -> string



(*** Fonctions de traduction
     de parties du modèle UML en parties de machines B ***)

(** transcrit la multiplicité d'une classe à l'aide d'inégalités
sur le cardinal de l'ensemble des objets de la classe
(contrainte injectée par la suite dans un invariant B) *)
val gen_card : Uml.multiplicity -> string -> B.predicate list

(** génère une partie d'invariant B correspondant au typage de l'ensemble
des objets d'une classe : l'ensemble des objets existants (défini comme variable B)
est inclus dans le l'ensemble de toutes les instances possibles de la classe
(défini dans la clause SETS) *)
val gen_invariant_sets : string -> B.predicate list

(** prend comme argument une liste d'attributs UML
@return la liste des noms de ces attributs
        (destinée à une clause VARIABLES) *)
val gen_attributes : Uml.attribute list -> string list

(** engendre les substitutions d'initialisation
des variables B correspondant à des attributs UML *)
val gen_init_attributes : Uml.attribute list -> B.substitution list

(** génère le typage des attributs d'une classe (injecté dans une clause INVARIANT) :
la variable B correspondante est soit une relation, soit une fonction partielle,
soit une fonction totale, selon la multiplicité de l'attribut UML *)
val gen_invariant_attributes :
  Uml.attribute list -> string -> B.predicate list

(** produit une partie d'invariant B qui traduit la notion UML de généralisation :
l'ensemble des objets d'une classe est inclus dans l'ensemble des objets
de chaque super-classe dont la classe hérite *)
val gen_invariant_uses : string -> Uml.inheritance list -> B.predicate list

(** pour chaque classe est générée une opération B
symbolisant la création d'une nouvelle instance de la classe *)
val create_operation : string -> B.operation

(** pour chaque classe est générée une opération B
symbolisant la destruction d'une instance donnée de la classe *)
val destroy_operation : string -> B.operation

(** transcription d'une opération UML en une opération B *)
val gen_class_opers : Uml.operation -> B.operation

(** création, dans la machine 'système' (celle qui inclut les autres machines),
d'une clause VARIABLES traduisant les associations entre classes du modèle UML *)
val gen_variables_assoc : Uml.association list -> B.clause

(** engendre les substitutions d'initialisation des variables B correspondant
aux associations UML : à chaque variable est affecté l'ensemble vide *)
val gen_init_assoc : Uml.association list -> B.substitution list

(** créé le typage d'associations UML en fonction de leurs multiplicités
(injecté ensuite dans un invariant B) *)
val gen_invariant_assoc : Uml.association list -> B.predicate list

(** traduction des agrégations UML (destiné à l'invariant
de la machine 'système', celle qui inclut les autres machines B) *)
val gen_invariant_aggregate : Uml.association list -> B.predicate list

(** prend comme arguments une liste d'associations UML et un nom de classe
@return les noms des associations qui dénotent des relations de composition
        (destinés à produire des variables B) *)
val gen_variables_compose : Uml.association list -> Uml.name -> string list

(** prend comme arguments une liste d'associations UML et un nom de classe
@return les noms des classes qui composent cette classe
        (destinés à une clause INCLUDES) *)
val gen_includes_compose : Uml.association list -> Uml.name -> string list

(** créé les substitutions d'initialisation des variables B
symbolisant les relations UML de composition *)
val gen_init_compose :
  Uml.association list -> Uml.name -> B.substitution list

(** génère une partie d'invariant destinée à traduire les compositions
(produit des relations B, des fonctions partielles ou des fonctions totales,
selon les cardinalités des associations UML) *)
val gen_invariant_compose :
  Uml.association list -> Uml.name -> B.predicate list

(** prend comme arguments une liste d'associations et une liste de classes
@return les noms des machines qu'il faudra inclure dans la machine 'système' *)
val gen_includes_system :
  Uml.association list -> Uml.uml_class list -> string list

(** pour une association UML donnée est générée une opération B
symbolisant la création d'une instance de l'association
(entre deux objets existants) *)
val create_association : string -> string -> string -> B.operation

(** pour une association UML donnée est générée une opération B
symbolisant la destruction d'une instance de l'association
(entre deux objets existants) *)
val destroy_association : string -> string -> string -> B.operation

(** engendre une liste d'opérations de création et de destruction d'instances
à partir d'une liste d'associations UML *)
val gen_assoc_operations : Uml.association list -> B.operation list

(** création, à partir de la liste des diagrammes d'états-transitions
d'une classe, d'ensembles énumérés représentant les ensembles d'états possibles
pour les objets de la classe (destinés à une clause SETS) *)
val gen_state_sets : string -> Uml.state_machine list -> B.set list

(** création, à partir de la liste des diagrammes d'états-transitions
d'une classe, d'une liste de noms destinés à devenir les variables B
qui symbolisent l'état courant de chaque instance de la classe *)
val gen_states_variables : Uml.state_machine list -> string -> string list

(** typage des variables B représentant l'état courant des instances de classes :
il s'agit, pour chaque diagramme d'états-transitions, d'une fonction totale
de l'ensemble des objets existants vers l'ensemble des états possibles
(prédicats injectés par la suite dans un invariant B) *)
val gen_invariant_states :
  Uml.state_machine list -> string -> B.predicate list

(** substitutions d'initialisation des variables B
symbolisant l'état courant des instances de classes :
à chaque variable est affecté l'ensemble vide *)
val gen_init_states : Uml.state_machine list -> string -> B.substitution list

(** renvoie le nom d'un état UML (état atomique, initial ou final) *)
val match_state : Uml.state -> Uml.name

(** génère les opérations B correspondant aux transitions
des diagrammes d'états-transitions d'une classe
(précondition: l'objet est dans l'état source,
substitution: on affecte l'état destination à l'objet) *)
val gen_oper_states : Uml.state_machine list -> Uml.name -> B.operation list

(** prend comme argument une liste de classes UML
@return une liste de couples (x,y) où :
        - x est le nom d'une classe de la liste
        - y est la liste des diagrammes d'états-transitions liés à cette classe *)
val flat_classes :
  Uml.uml_class list -> (Uml.name * Uml.state_machine list) list

(** prend comme arguments un nom de classe
et une liste de diagrammes d'états-transitions
@return une liste de couples (x,y) où :
        - x est toujours le nom de classe passé en paramètre
        - y est la liste des transitions d'un des diagrammes d'états-transitions *)
val flat_states :
  Uml.name -> Uml.state_machine list -> (Uml.name * Uml.transition list) list

(** prend comme arguments un nom de classe et une liste de transitions UML
@return une liste de couples (x,y) où :
        - x est toujours le nom de classe passé en paramètre
        - y est l'une des transitions de la liste *)
val flat_transit :
  Uml.name -> Uml.transition list -> (Uml.name * Uml.transition) list

(** prend comme argument une liste de classes UML et applique
successivement les fonctions flat_classes, flat_states et flat_transit
@return une liste de couples (x,y) où :
        - x est le nom d'une classe de la liste
        - y est l'une des transitions de cette classe *)
val flat_event : Uml.uml_class list -> (Uml.name * Uml.transition) list

(** prend comme argument une liste de couples (x,y),
où x est un nom de classe UML et y l'une des transitions de cette classe,
et extrait l'événement, l'état source, l'état destination,
la garde et l'action de chaque transition *)
val fact_event :
  (Uml.name * Uml.transition) list ->
  (Uml.event * Uml.name * (Uml.source * Uml.target * Uml.guard * Uml.action) list) list

(** prend comme argument une liste de triplets issue de la fonction fact_event,
et supprime de cette liste les événements anonymes *)
val clean_lst_1 : (Uml.event * Uml.name * 'a) list -> (Uml.event * Uml.name * 'a) list

(** prend comme argument une liste de couples issue de la fonction flat_event,
et supprime de cette liste les transitions dont l'action est anonyme *)
val clean_lst_2 : (Uml.name * Uml.transition) list -> (Uml.name * Uml.transition) list

(** génère les opérations B traduisant les événements UML,
qui fonctionnent comme des déclencheurs de transitions
(opérations destinées à la machine 'système' incluant les autres machines) *)
val gen_oper_event : Uml.uml_class list -> B.operation list

(** convertit des invariants OCL en prédicats B
(injectés ensuite dans une clause INVARIANT) *)
val gen_invariant_constraint : Uml.ocl_constraint list -> B.predicate list

(** convertit des pré et post-conditions OCL en pré-conditions et substitutions B
et les incorpore aux opérations B appropriées *)
val gen_oper_constraint :
  B.operation list -> Uml.ocl_constraint list -> B.operation list

(** introduit dans une clause OPERATIONS une liste d'opérations B *)
val merge_oper : B.clause -> B.operation list -> B.clause



(*** Fonction principale de traduction d'un modèle UML en machines B ***)

(** convertit un modèle UML en une liste de machines B *)
val gen_b_ast : Uml.model -> B.amn list



(*** Décompilation des machines B ***)

(** sauvegarde dans le répertoire spécifié un jeu de machines B
(fichiers .mch et .ref) *)
val store : string -> B.amn list -> unit



(*** Création d'un raffinement ***)

(** prend en arguments deux machines B
et fait de la seconde un raffinement de la première *)
val gen_ref : B.amn list -> B.amn list -> B.amn list

(** ??? (non utilisé) ??? *)
val gen_ref_ast : Uml.model -> Uml.model -> Uml.model



(*** Ajout d'un préfixe devant les noms d'attributs et d'opérations
qui apparaissent dans plusieurs classes du modèle ***)

(** prend comme argument une liste de classes
@return un couple formé de la liste des noms qui apparaissent
        dans plusieurs classes, et de la liste de toutes les classes *)
val find_identical :
  Uml.uml_class list ->
  (Uml.name * int) list -> Uml.name list -> Uml.name list * Uml.name list

(** prend comme argument une liste de noms de classes
@return une liste associative (nom_de_classe, préfixe_correspondant),
        tous les préfixes étant différents *)
val find_all_prefixes : string list -> (string * string) list

(** prend comme arguments une liste de classes,
une liste de noms qui apparaissent dans plusieurs classes
et une liste associative (nom_de_classe, préfixe_correspondant)
@return la liste de classes, dans lesquelles les noms
        d'attributs et/ou d'opérations qui apparaissaient
        dans d'autres classes ont été préfixés *)
val modif_identical :
  Uml.uml_class list -> Uml.name list -> (Uml.name * string) list ->
  Uml.uml_class list

(** ajout d'un préfixe devant les noms d'attributs et d'opérations
qui apparaissent de façon identique dans plusieurs classes
(afin d'éviter les conflits de noms lors de la traduction en machines B) *)
val resolve_name_conflicts : Uml.model -> Uml.model



(*** Chargement du modèle UML ***)

(** prend en argument un fichier XML susceptible d'être parsé par ioXML
(il faut au préalable avoir appliqué sur le fichier XMI que génère Poseidon
la feuille de style xmi2uml.xsl: `run <nom>.xmi`) ;
le deuxième paramètre sert éventuellement à produire des raffinements *)
val uml_to_b : string -> string -> string -> unit

