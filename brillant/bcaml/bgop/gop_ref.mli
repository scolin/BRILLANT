
(** Proof Obligation generation for REFINEMENT components
@author Samuel Colin*)

(**Create the PO required by parameter refinement, as in B Book [4.1]

@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val params : Project.t -> Blast.id -> Po_adt.t list

(**Create the PO required by assertions refinement, as in B Book [4.2]

@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val assertions : Project.t -> Blast.id -> Po_adt.t list

(**Create the PO required by initialization refinement, as in B Book [4.3]

@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val invariant : Project.t -> Blast.id -> Po_adt.t list

(**Create the PO required by operation refinement, as in B Book [4.3]

@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val operations : Project.t -> Blast.id -> Po_adt.t list
