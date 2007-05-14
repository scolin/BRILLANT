open Ptypes

module Affichage :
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
      val print_clause : Logic.formula clause -> unit
      val print_clause_list : Logic.formula clause list -> unit
      val print_proof : int -> Logic.formula clause list -> unit
    end
