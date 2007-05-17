open Ptypes

module Majlistes :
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
      val tauto : Logic.formula clause -> bool
      val subsume :
        Logic.formula clause -> Logic.formula clause -> bool
      val majcndats :
        Logic.formula clause ->
        Logic.formula clause list ->
        Logic.formula clause list -> Logic.formula clause list
      val majdjvues :
        Logic.formula clause ->
        Logic.formula clause list -> Logic.formula clause list
    end
