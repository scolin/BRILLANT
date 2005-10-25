(** Proof Obligation generation for MACHINE components
@author Samuel Colin *)

(**Create PO basically required by any machine

@param project the current project
@param mchid the machine that is to be parsed*)
val initialization : Project.t -> Blast.id -> Po_adt.t list

(**Create PO basically required by assertions

@param project the current project
@param mchid the machine that is to be parsed*)
val assertions : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by operations

@param project the current project
@param mchid the machine that is to be parsed*)
val operations : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included parameters

@param project the current project
@param mchid the machine that is to be parsed*)
val includes_params : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included assertions

@param project the current project
@param mchid the machine that is to be parsed*)
val includes_assertions : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included operations

@param project the current project
@param mchid the machine that is to be parsed*)
val includes_operations : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included invariants

@param project the current project
@param mchid the machine that is to be parsed*)
val includes_invariant : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included invariants

@param project the current project
@param mchid the machine that is to be parsed*)
val uses_invariant : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included assertions

@param project the current project
@param mchid the machine that is to be parsed*)
val uses_assertions : Project.t -> Blast.id -> Po_adt.t list

(**Create PO required by included operations

@param project the current project
@param mchid the machine that is to be parsed*)
val uses_operations : Project.t -> Blast.id -> Po_adt.t list
