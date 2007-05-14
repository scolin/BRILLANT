open Ptypes

module Prover :
  functor (Logic : Logic.Logic) ->
    sig
      module Ty :
        sig
          exception Probleme
          exception Elim
          type litteral = Logic.formula
          type proof_tree = (litteral clause, litteral) tree
          val ordre : 'a clause -> 'b clause -> int
          val longueur : Logic.formula -> int
          val cndats : litteral clause list ref
          val djvues : litteral clause list ref
          val allclauses : litteral clause list ref
        end
      module Af :
        sig
          module Ty :
            sig
              exception Probleme
              exception Elim
              type litteral = Logic.formula
              type proof_tree = (litteral clause, litteral) tree
              val ordre : 'a clause -> 'b clause -> int
              val longueur : Logic.formula -> int
              val cndats : litteral clause list ref
              val djvues : litteral clause list ref
              val allclauses : litteral clause list ref
            end
          val print_clause : Logic.formula clause -> unit
          val print_clause_list : Logic.formula clause list -> unit
          val print_proof : int -> Logic.formula clause list -> unit
        end
      module Maj :
        sig
          module Ty :
            sig
              exception Probleme
              exception Elim
              type litteral = Logic.formula
              type proof_tree = (litteral clause, litteral) tree
              val ordre : 'a clause -> 'b clause -> int
              val longueur : Logic.formula -> int
              val cndats : litteral clause list ref
              val djvues : litteral clause list ref
              val allclauses : litteral clause list ref
            end
          val tauto : Logic.formula clause -> bool
          val subsume :
            Logic.formula clause -> Logic.formula clause -> bool
          val majcndats :
            Logic.formula clause ->
            Logic.formula clause list ->
            Logic.formula clause list ->
            Logic.formula clause list
          val majdjvues :
            Logic.formula clause ->
            Logic.formula clause list ->
            Logic.formula clause list
        end
      exception Build_fails
      val initclause : 'a clause
      val new_num_clause : unit -> int
      val pos_neg_list :
        Logic.formula list -> Logic.formula list * Logic.formula list
      val get_renaming_clause :
	Logic.renaming ->
        Logic.formula clause ->
	Logic.renaming
      val rename_clause :
        Logic.renaming ->
        Logic.formula clause ->
        Logic.formula clause
      val add_hyplist_to_cndats : (Logic.formula * (int option) ) list -> unit
      val add_goal_to_cndats : Logic.formula -> unit
      val merge_perso : ('a -> 'a -> int) -> 'a list -> 'a list -> 'a list
      val setifie : ('a -> 'a -> int) -> 'a list -> 'a list
      val add_lists_formulae :
        Logic.formula list -> Logic.formula list -> Logic.formula clause -> Logic.formula clause
      val add_lists_formulae_cond :
        (bool -> Logic.formula -> Logic.formula -> int) ->
        Logic.formula list -> Logic.formula list -> Logic.formula clause -> Logic.formula clause
      val merge :
        int ->
        Logic.formula ->
        Logic.formula clause ->
        Logic.formula clause ->
        Logic.formula list ->
        Logic.formula list -> Logic.formula clause
      val iter1 :
        Ty.litteral ->
        bool ->
        Ty.litteral clause ->
        (Ty.litteral -> bool -> Ty.litteral clause -> 'a) -> unit
      val iter2 :
        Ty.litteral clause ->
        (Ty.litteral -> bool -> Ty.litteral clause -> 'a) -> unit
      val apply_subst_clause :
        Logic.substitution ->
        Logic.formula clause -> Logic.formula clause
      val build_resolvante :
        Logic.formula clause ->
        Logic.formula ->
        Logic.formula clause ->
        Logic.formula ->
        int * Logic.formula * Logic.formula clause *
        Logic.formula clause * Logic.formula list * Logic.formula list
      val add_resol :
        Ty.litteral clause ->
        Logic.formula -> Ty.litteral clause -> Logic.formula -> unit
      val all_resol :
        Ty.litteral clause -> Ty.litteral clause -> unit
      val list_sub : 'a list -> int -> 'a list
      val prove : (Logic.formula * (int option) ) list -> Logic.formula -> unit
    end
