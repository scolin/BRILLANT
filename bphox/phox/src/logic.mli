open Types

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

module Logic : Logic with type formula = expr and type constraints = unit
