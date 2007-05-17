
type poidsclause = int



(* fonction d'ordre sur les poids pour éviter les poids très négatifs, on regarde les valeurs absolues *)

let ordrepoids p1 p2 =
  compare (abs p1) (abs p2)



(* Taille de la liste cndats *)

let taillecndats = ref 0



(* Poids maximal global *)

let pdsmax_global = ref 51

let pdsmoy_global () = !pdsmax_global/5



(* Poids maximal dans cndats *)

let pdsmax_cndats = ref 0



(* initialise un poids en fonction d'un entier de départ *)

let initpoids n = match n with
| Some n -> min n (pdsmoy_global ())
| None -> pdsmoy_global ()


(* calcule le poids d'une clause après résolution *)
(* plus l'unificateur est gros, plus c'est lourd *)
(* plus l est grand, moins c'est lourd *)
(* n est la taille de l'unificateur *)
(* ciw sont les poids des clauses parents *)
(* nci sont les cardinaux des clauses parents *)
(* l est la taille du littéral résolu *)

let pds_res ~n ~c1w ~nc1 ~c2w ~nc2 ~l = abs ((c1w+1)*nc1 + (c2w+1)*nc2 - l) + n


(* calcule le poids d'une clause après utilisation d'une règle *)
(* wr est le poids de la règle *)
(* pds est le poids de la clause *)

let pds_rule ~pds ~wr ~useagain = if useagain then pds else pds + wr



let affpds w = Format.print_int w
