open Logic
open Typespoids

type adresse = bool list

type 'a origine =
    Resol of int * int * 'a
  | Decomp of int * 'a * string (* le string est le nom de la règle *)
  | Donne

type 'a clause =
    {
     litx_pos : 'a list   ;
     litx_neg : 'a list   ;
     poids : poidsclause  ;
     vientde : 'a origine ;
     numero : int
   }

type ('a, 'b) tree =
    Feuille of 'a
  | N2 of 'a * 'b * ('a, 'b) tree * ('a, 'b) tree
  | N1 of 'a * 'b * string * ('a, 'b) tree

(* Exceptions de sortie du prouveur *)

exception Proved

exception Prove_fails



(* Variable du mode verbeux *)

let verbose = ref 1

(* Variable qui restreint la liste des candidats *)

let maxcndts = ref 20

(* Variable pour savoir si l'on trace la preuve *)

let trace_proof = ref true

(* donne le numéro de la clause vide *)

let empty_clause = ref 0

(* calcul en temps réel du nombre decandidats *)

let taillecndats = ref 0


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

module Types(Logic:Logic) = struct

  open Logic


(* Exceptions *)


(* Cas de mauvaise lecture d'une formule ou cas impossible *)

  exception Probleme

(* Permet d'éliminer une clause : subsumée ou vraie (donc inutile) *)

  exception Elim

(* Sortie quand la preuve est faite, ie la clause vide est trouvée *)

  type litteral = formula (* formula est donnée dans Logic *)

  type proof_tree = (litteral clause,litteral) tree

(* fonction d'ordre sur les clauses par leur poids *)

  let ordre c1 c2 = 
    ordrepoids c1.poids c2.poids



  let longueur f = (* défini dans Logic *)
    size f


(* cndats définie comme valeur globale *)

  let cndats : (litteral clause list) ref = ref []

(* djvues définie comme valeur globale *)

  let djvues : (litteral clause list) ref = ref []

(* allclauses définie comme valeur glogale *)

  let allclauses : (litteral clause list) ref = ref []

end
