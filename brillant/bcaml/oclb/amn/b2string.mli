(*** $Id$ ***)

(** {5 Décompilateur d'expressions B }
@author 
@version 
*)



(** {3 Fonctions auxiliaires } *)

(** ajout d'un séparateur entre les éléments d'une liste
@param k une liste de chaînes de caractères
@param t le séparateur à introduire
@return [ separateur ["a";"b"] "/" = ["a/";"b"] ] *)
val separateur : string list -> string -> string list

(** concaténation d'une liste de chaînes de caractères *)
val list_string : string list -> string

(** écriture d'une liste de chaînes de caractères,
le séparateur d'éléments étant donné *)
val lsep_str : string list -> string -> string

(** écriture d'une liste de chaînes de caractères sous un certain format
@return [ entree ["a";"b"] = "\ta\n\tb\n" ], avec les notations :
        "\t" = tabulation et "\n" = saut de ligne *)
val entree : string list -> string



(** {3 PASSAGE DE LA SYNTAXE ABSTRAITE A LA SYNTAXE CONCRETE B  } *)

(** passage de la syntaxe abstraite à la syntaxe concrète des types *)
val code_type : B.uml_type -> string

(** codage des relations (fonctions) *)
val fonct : B.type_relation -> string

(** codage des expressions gauches *)
val exp_gauche : B.expr_left -> string

(** codage des opérateurs *)
val code_op : B.op -> string

(** codage des expressions droites *)
val exp_droite : B.expr_right -> string

(** codage des opérateurs utilisés dans la syntaxe des prédicats *)
val relation : B.elem_rel -> string

(** codage des prédicats *)
val pred : B.predicate -> string

(** codage des définitions *)
val code_def : B.def list -> string list

(** codage des substitutions *)
val sub : B.substitution -> string

(** codage d'une opération *)
val oper : B.operation -> string

(** application du codage d'une opération à une liste d'opérations *)
val liste_oper : B.operation list -> string

(** codage des ensembles *)
val code_sets : B.set -> string

(** codage des différentes clauses *)
val clauses :
  B.sets * B.uses * B.extends * B.includes * B.promotes * B.definitions *
  B.variables * B.invariant * B.initialisation * B.operations -> string

(** codage d'une machine *)
val machine : B.amn -> string



(** {3 TRADUCTION DE L'ARBRE B EN UNE CHAINE DE CARACTERES } *)

(** ??? écriture des ensembles de base (-> incomplet ?) ??? *)	
val var_str : B.uml_type -> string

(** ??? écriture des opérateurs (-> incomplet ?) ??? *)	
val op_str : B.op -> string

(** écriture des expressions gauches *)
val exp_gauche_str : B.expr_left -> string

(** écriture des expressions droites susceptibles de résulter de
la traduction d'une expression OCL en une expression B *)
val exp_str : B.expr_right -> string

(** écriture des opérateurs utilisés dans la syntaxe des prédicats *)
val relation_str : B.elem_rel -> string

(** écriture des prédicats *)
val pred_str : B.predicate -> string

(** écriture des alias *)
val def_str : B.def -> string

(** écriture des opérations *)
val oper_str : B.operation -> string

(** écriture d'une machine B *)
val const_str : B.amn -> string

