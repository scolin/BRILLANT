(**This section includes all the functions that generate POs related to machines
@author Samuel Colin *)

(**Look if machine-related POs have to be created for this machine.
@author Samuel Colin
@param ast the machine that is to be parsed*)
val candidate_simple_po : Blast.amn -> bool

(**Look if include-machine-related POs have to be created for this machine.
@author Samuel Colin
@param ast the machine that is to be parsed*)
val candidate_includes_po : Blast.amn -> bool

(**Look if import-machine-related POs have to be created for this machine.
@author Samuel Colin
@param ast the machine that is to be parsed*)
val candidate_uses_po : Blast.amn -> bool

(**Create PO basically required by any machine
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Initialization : Project.project -> Blast.id -> Po_adt.t list

(**Create PO basically required by assertions
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Assertions : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by operations
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Operations : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included parameters
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Includes_params : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included assertions
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Includes_assertions : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included operations
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Includes_operations : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included invariants
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Includes_invariant : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included invariants
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Uses_invariant : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included assertions
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Uses_assertions : Project.project -> Blast.id -> Po_adt.t list

(**Create PO required by included operations
@author Samuel Colin
@param project the current project
@param mchid the machine that is to be parsed*)
val po_Uses_operations : Project.project -> Blast.id -> Po_adt.t list
