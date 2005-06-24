(**This section includes all the functions that generate POs related to refinements
@author Samuel Colin*)

(**The purpose of this function is to determine if there is POs linked to refinement paramater to create
@author Samuel Colin
@param ast the candidate*)
val candidate_refines_params_po : Blast.amn -> bool

(**The purpose of this function is to determine if there is POs linked to refinement to create
@author Samuel Colin
@param ast the candidate*)
val candidate_refines_po : Blast.amn -> bool

(**Create the PO required by parameter refinement, as in B Book [4.1]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Refines_params : Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by assertions refinement, as in B Book [4.2]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Refines_assertions : Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by initialization refinement, as in B Book [4.3]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Refines_invariant : Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by operation refinement, as in B Book [4.3]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Refines_operations : Project.project -> Blast.id -> Po_adt.t list
