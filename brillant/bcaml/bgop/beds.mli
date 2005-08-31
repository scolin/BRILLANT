(**This section includes all the functions that generate POs related to EDS
@author Samuel Colin
@author Tisserant Pierre*)

(*(**Create an ID variable
@author Samuel Colin*)
val mk_Idvar : Blast.expr

(**Create an expression composed of an empty sequence and the first argument
@author Samuel Colin
@param s the second part of the expression*)
val mk_Seq : Blast.expr -> Blast.expr

(**Create the expr of an atomic predicate
@author Samuel Colin
@param var the variable of the atomic expression
@param expr the expression of the atomic expression*)
val mk_In : Blast.expr -> Blast.expr -> Blast.expr

(**Create an atomic predicate
@author Samuel Colin
@param var the variable of the atomic expression
@param expr the expression of the atomic expression*)
val mk_PredIn : Blast.expr -> Blast.expr -> Blast.predicate

(**Create a 'true' constant
@author Samuel Colin
@param var the variable of the atomic expression
@param expr the expression of the atomic expression*)
val mkTrue : Blast.expr

(**Create a 'true' constant
@author Samuel Colin
@param var the variable of the atomic expression
@param expr the expression of the atomic expression*)
val mkPredBin :
  Bbop.bop2 -> Blast.predicate -> Blast.predicate -> Blast.predicate

(**Create a 'and' binary predicat between the arguments
@author Samuel Colin
@param x the first predicate
@param y the second predicate*)
val mk_PredAnd : Blast.predicate -> Blast.predicate -> Blast.predicate

(**Create a 'implie' binary predicat between the arguments
@author Samuel Colin
@param x the first predicate
@param y the second predicate*)
val mk_PredImplies : Blast.predicate -> Blast.predicate -> Blast.predicate*)

(**Apply the Delta M operator on the given expr
@author Samuel Colin
@param expr the expression*)
val deltaE : Blast.expr -> Blast.expr

(**Apply the Delta M operator on the given predicate
@author Samuel Colin
@param pred the predicate*)
val deltaP : Blast.predicate -> Blast.predicate

(**Generate EDS PO related to properties
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_generate_properties : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to initialization
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_generate_initialization : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to invariant
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_generate_invariant : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to assertion
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_generate_assertion : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to precondition
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_generate_precondition : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to operation
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_generate_operations : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to refinements' parameters
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_ref_params : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to refinements' initialisation
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_ref_initialization : Project.t -> Blast.id -> Po_adt.t list


(**Generate EDS PO related to refinements' invariant
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_ref_invariant : Project.t -> Blast.id -> Po_adt.t list

(**Generate EDS PO related to refinements' operations
@author Tisserant Pierre
@param expr the expr to be parsed*)
val eds_ref_operation : Project.t -> Blast.id -> Po_adt.t list
