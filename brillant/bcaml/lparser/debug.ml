(* $Id$ *)

open Blexer

open Bparser


let affiche_debug t = 
  let af str = 
  output_string stdout ("lecture de : < "^str^" >\n") ; 
     flush stdout
  in
  match t with 
    EOF -> ()
  | B_AT (str) -> af str
  | B_NUMBER (str) -> af str
  | B_STRING (str) -> af str
  | B_IDENTIFIER (str) -> af str
  | B_UPPERIDENT (str) -> af str
  | B_CURLYOPEN (str) -> af str
  | B_CURLYCLOSE (str) -> af str
  | B_MACHINE (str) -> af str
  | B_CONSTRAINTS (str) -> af str
  | B_SEES (str) -> af str
  | B_SETS (str) -> af str
  | B_CONSTANTS (str) -> af str
  | B_CONCRETE_CONSTANTS (str) -> af str
  | B_ABSTRACT_CONSTANTS (str) -> af str
  | B_VISIBLE_CONSTANTS (str) -> af str
  | B_HIDDEN_CONSTANTS (str) -> af str
  | B_PROPERTIES (str) -> af str
  | B_INCLUDES (str) -> af str
  | B_PROMOTES (str) -> af str
  | B_EXTENDS (str) -> af str
  | B_USES (str) -> af str
  | B_VARIABLES (str) -> af str
  | B_CONCRETE_VARIABLES (str) -> af str
  | B_ABSTRACT_VARIABLES (str) -> af str
  | B_VISIBLE_VARIABLES (str) -> af str
  | B_HIDDEN_VARIABLES (str) -> af str
  | B_INVARIANT (str) -> af str
  | B_INITIALISATION (str) -> af str
  | B_OPERATIONS (str) -> af str
  | B_REFINEMENT (str) -> af str
  | B_REFINES (str) -> af str
  | B_IMPLEMENTATION (str) -> af str
  | B_IMPORTS (str) -> af str
  | B_DEFINITIONS (str) -> af str
  | B_DefIdent (str) -> af str
  | B_VALUES (str) -> af str
  | B_ASSERTIONS (str) -> af str
  | B_or (str) -> af str
  | B_setminus (str) -> af str
  | B_circ (str) -> af str
  | B_not (str) -> af str
  | B_SKIP (str) -> af str
  | B_BEGIN (str) -> af str
  | B_PRE (str) -> af str
  | B_IF (str) -> af str
  | B_THEN (str) -> af str
  | B_ELSIF (str) -> af str
  | B_ELSE (str) -> af str
  | B_ASSERT (str) -> af str
  | B_ANY (str) -> af str
  | B_WHERE (str) -> af str
  | B_LET (str) -> af str
  | B_BE (str) -> af str
  | B_IN (str) -> af str
  | B_CHOICE (str) -> af str
  | B_OR (str) -> af str
  | B_SELECT (str) -> af str
  | B_WHEN (str) -> af str
  | B_CASE (str) -> af str
  | B_OF (str) -> af str
  | B_EITHER (str) -> af str
  | B_VAR (str) -> af str
  | B_WHILE (str) -> af str
  | B_DO (str) -> af str
  | B_VARIANT (str) -> af str
(*MG
  | B_BOOL (str) -> af str
*)
  | B_NAT (str) -> af str
  | B_NATONE (str) -> af str
  | B_NATURAL (str) -> af str
  | B_NATURALONE (str) -> af str
  | B_INT (str) -> af str
  | B_INTEGER (str) -> af str
  | B_false (str) -> af str
  | B_true (str) -> af str
  | B_POW (str) -> af str
  | B_FIN (str) -> af str
  | B_POWONE (str) -> af str
  | B_FINONE (str) -> af str
  | B_union (str) -> af str
  | B_inter (str) -> af str
  | B_UNION (str) -> af str
  | B_INTER (str) -> af str
  | B_id (str) -> af str
  | B_dom (str) -> af str
  | B_cod (str) -> af str
  | B_ran (str) -> af str
(*MG  | B_iterate (str) -> af str *)
  | B_closure (str) -> af str
  | B_closureone (str) -> af str
  | B_card (str) -> af str
  | B_max (str) -> af str
  | B_min (str) -> af str
  | B_mod (str) -> af str
  | B_SIGMA (str) -> af str
  | B_PI (str) -> af str
  | B_seq (str) -> af str
  | B_iseq (str) -> af str
  | B_seqone (str) -> af str
  | B_iseqone (str) -> af str
  | B_perm (str) -> af str
  | B_conc (str) -> af str
  | B_front (str) -> af str
  | B_tail (str) -> af str
  | B_first (str) -> af str
  | B_last (str) -> af str
  | B_size (str) -> af str
  | B_rev (str) -> af str
  | B_bool (str) -> af str
  | B_END (str) -> af str
  | B_minus (str) -> af str
  | B_tilde (str) -> af str
  | B_plus (str) -> af str
  | B_power (str) -> af str
  | B_concatseq (str) -> af str
  | B_mul (str) -> af str
  | B_div (str) -> af str
  | B_egal (str) -> af str
  | B_opdef (str) -> af str
  | B_conjonction (str) -> af str
  | B_less (str) -> af str
  | B_greater (str) -> af str
  | B_comma (str) -> af str
  | B_semicolon (str) -> af str
  | B_in (str) -> af str
  | B_dollars (str) -> af str
  | B_setin (str) -> af str
  | B_equivalence (str) -> af str
  | B_subset (str) -> af str
  | B_notsubset (str) -> af str
  | B_implies (str) -> af str
  | B_strictsubset (str) -> af str
  | B_notstrictsubset (str) -> af str
  | B_notin (str) -> af str
  | B_notequal (str) -> af str
  | B_lessorequal (str) -> af str
  | B_greaterorequal (str) -> af str
  | B_partialfunc (str) -> af str
  | B_relation (str) -> af str
  | B_rel (str) -> af str
  | B_fnc (str) -> af str
  | B_relcomp (str) -> af str
  | B_totalfunc (str) -> af str
  | B_totalsurject (str) -> af str
  | B_partialsurject (str) -> af str
  | B_totalinject (str) -> af str
  | B_partialinject (str) -> af str
  | B_bijection (str) -> af str
  | B_operationsig (str) -> af str
  | B_simplesubst (str) -> af str
  | B_PARENOPEN (str) -> af str
  | B_PARENCLOSE (str) -> af str
  | B_BRACKOPEN (str) -> af str
  | B_BRACKCLOSE (str) -> af str
  | B_quoteident (str) -> af str
  | B_parallelcomp (str) -> af str
(*      | B_relprodparallel (str) -> af str*)
  | B_mapletorpair (str) -> af str
  | B_domainrestrict (str) -> af str
  | B_rangerestrict (str) -> af str
  | B_domainsubstract (str) -> af str
  | B_rangesubstract (str) -> af str
  | B_overrideforward (str) -> af str
  | B_overridebackward (str) -> af str
  | B_relprod (str) -> af str
  | B_preppendseq (str) -> af str
  | B_appendseq (str) -> af str
  | B_prefixseq (str) -> af str
  | B_suffixseq (str) -> af str
  | B_natsetrange (str) -> af str
  | B_unionsets (str) -> af str
  | B_intersectionsets (str) -> af str
  | B_lambda (str) -> af str
  | B_emptyset (str) -> af str
  | B_seqempty (str) -> af str
  | B_point (str) -> af str
  | B_such (str) -> af str
  | B_forall (str) -> af str
  | B_exists (str) -> af str
  | B_double_egal (str) -> af str
  | B_MAXINT (str) -> af str
  | B_MININT (str) -> af str
  | B_prjone (str) -> af str
  | B_prjtwo (str) -> af str
  | B_garde (str) -> af str
  | B_succ (str) -> af str
  | B_pred (str) -> af str
  | B_become (str) -> af str
  | B_becomesuch (str) -> af str
  | B_quote (str) -> af str
  | B_struct (str) -> af str
  | B_rec (str) -> af str
  |	_ -> af "!!!!!UNKNOW TOKEN!!!!!!"
;;


