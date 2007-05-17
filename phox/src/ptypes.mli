type adresse = bool list
type 'a origine = Resol of int * int * 'a | Decomp of int * 'a * string | Donne
type 'a clause = {
  litx_pos : 'a list;
  litx_neg : 'a list;
  poids : Typespoids.poidsclause;
  vientde : 'a origine;
  numero : int;
}
type ('a, 'b) tree =
    Feuille of 'a
  | N2 of 'a * 'b * ('a, 'b) tree * ('a, 'b) tree
  | N1 of 'a * 'b * string * ('a, 'b) tree
exception Proved
exception Prove_fails
val verbose : int ref
val maxcndts : int ref
val trace_proof : bool ref
val empty_clause : int ref
val taillecndats : int ref
module type Types =
  sig
    type litteral
    type proof_tree
    val ordre : litteral clause -> litteral clause -> int
    val longueur : litteral -> int
    val cndats : litteral clause list ref
    val djvues : litteral clause list ref
    val all_clauses : litteral clause list ref
  end
module Types :
  functor (Logic : Logic.Logic) ->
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
