(**This section includes all the functions that generate POs related to implements
@author Samuel Colin*)

(**The purpose of this function is to determine if there is POs linked to implement parameter to create
@author Samuel Colin
@param ast the candidate*)
val candidate_implements_params_po : Blast.amn -> bool

(**The purpose of this function is to determine if there is POs linked to implement to create
@author Samuel Colin
@param ast the candidate*)
val candidate_implements_po : Blast.amn -> bool

(**Create the PO required by parameter implements
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Implements_params : Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by assertions implements, as in B Book [5.3]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Implements_assertions : Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by initialization implements, as in B Book [5.4]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Implements_initialization :
  Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by operation implements
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Implements_operations : Project.project -> Blast.id -> Po_adt.t list

(**Create the PO required by value implements, as in B Book [5.2]
@author Samuel Colin
@param project the project corresponding to the machine
@param mchid the machine that is to be parsed*)
val po_Implements_values : Project.project -> Blast.id -> Po_adt.t list
