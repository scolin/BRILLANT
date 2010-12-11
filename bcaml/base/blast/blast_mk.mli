val mk_Machine : Blast.head -> Blast.clause list -> Blast.amn
val mk_Refinement : Blast.head -> Blast.id -> Blast.clause list -> Blast.amn
val mk_Implementation :
  Blast.head -> Blast.id -> Blast.clause list -> Blast.amn
val mk_EmptyTree : Blast.amn
val mk_amn : 'a -> 'a
val mk_head : 'a -> 'b -> 'a * 'b
val mk_Definitions : Blast.def list -> Blast.clause
val mk_Constraints : Blast.predicate -> Blast.clause
val mk_Invariant : Blast.predicate -> Blast.clause
val mk_Variant : Blast.expr -> Blast.clause
val mk_Sets : Blast.set list -> Blast.clause
val mk_Initialisation : Blast.substitution -> Blast.clause
val mk_ConstantsConcrete : Blast.id list -> Blast.clause
val mk_ConstantsAbstract : Blast.id list -> Blast.clause
val mk_ConstantsHidden : Blast.id list -> Blast.clause
val mk_Properties : Blast.predicate -> Blast.clause
val mk_Values : (Blast.id * Blast.expr) list -> Blast.clause
val mk_VariablesConcrete : Blast.id list -> Blast.clause
val mk_VariablesAbstract : Blast.id list -> Blast.clause
val mk_VariablesHidden : Blast.id list -> Blast.clause
val mk_Promotes : Blast.id list -> Blast.clause
val mk_Assertions : Blast.predicate list -> Blast.clause
val mk_LocalOperations : Blast.operation list -> Blast.clause
val mk_Operations : Blast.operation list -> Blast.clause
val mk_Sees : Blast.id list -> Blast.clause
val mk_Uses : Blast.id list -> Blast.clause
val mk_Extends : Blast.instance list -> Blast.clause
val mk_Includes : Blast.instance list -> Blast.clause
val mk_Imports : Blast.instance list -> Blast.clause
val mk_clause : 'a -> 'a
val mk_Def : Blast.id -> Blast.id list -> Blast.defBody -> Blast.def
val mk_FileDef : string -> Blast.def
val mk_def : 'a -> 'a
val mk_ExprDefBody : Blast.expr -> Blast.defBody
val mk_SubstDefBody : Blast.substitution -> Blast.defBody
val mk_PredDefBody : Blast.predicate -> Blast.defBody
val mk_defBody : 'a -> 'a
val mk_SetAbstDec : Blast.id -> Blast.set
val mk_SetEnumDec : Blast.id -> Blast.id list -> Blast.set
val mk_set : 'a -> 'a
val mk_instance : 'a -> 'b -> 'a * 'b
val mk_TypeNatSetRange : Blast.expr -> Blast.expr -> Blast.type_B
val mk_TypeIdentifier : Blast.id -> Blast.type_B
val mk_TypeBaseSet : Blast.setName -> Blast.type_B
val mk_TypePFun : Blast.type_B -> Blast.type_B -> Blast.type_B
val mk_TypeProd : Blast.type_B -> Blast.type_B -> Blast.type_B
val mk_TypeSequence : Blast.type_B -> Blast.type_B
val mk_TypePowerset : Blast.type_B -> Blast.type_B
val mk_Untyped : Blast.type_B
val mk_type_B : 'a -> 'a
val mk_field : 'a -> 'b -> 'a * 'b
val mk_PredParen : Blast.predicate -> Blast.predicate
val mk_PredNegation : Blast.predicate -> Blast.predicate
val mk_PredExists : Blast.id list -> Blast.predicate -> Blast.predicate
val mk_PredForAll : Blast.id list -> Blast.predicate -> Blast.predicate
val mk_PredBin :
  Bbop.bop2 -> Blast.predicate -> Blast.predicate -> Blast.predicate
val mk_PredAtom : Bbop.bop2 -> Blast.expr -> Blast.expr -> Blast.predicate
val mk_PredCall : Blast.id -> Blast.expr list -> Blast.predicate
val mk_SubstApply : Blast.substitution -> Blast.predicate -> Blast.predicate
val mk_predicate : 'a -> 'a
val mk_operation : 'a -> 'b -> 'c -> 'd -> 'a * 'b * 'c * 'd
val mk_ExprParen : Blast.expr -> Blast.expr
val mk_ExprId : Blast.id -> Blast.expr
val mk_ExprFunCall : Blast.expr -> Blast.expr list -> Blast.expr
val mk_ExprBin : Bbop.op2 -> Blast.expr -> Blast.expr -> Blast.expr
val mk_ExprUn : Bbop.op1 -> Blast.expr -> Blast.expr
val mk_ExprSeq : Blast.exprSeq -> Blast.expr
val mk_ExprSet : Blast.exprSet -> Blast.expr
val mk_RelSet : Blast.expr -> Blast.expr -> Blast.expr
val mk_RelSeqComp : Blast.expr -> Blast.expr -> Blast.expr
val mk_ExprNumber : Blast.number -> Blast.expr
val mk_ExprBool : Blast.predicate -> Blast.expr
val mk_ExprBoolConstant : Blast.boolConstant -> Blast.expr
val mk_ExprString : string -> Blast.expr
val mk_ExprNuplet : Blast.expr list -> Blast.expr
val mk_ExprSIGMA :
  Blast.id list -> Blast.predicate -> Blast.expr -> Blast.expr
val mk_ExprPI : Blast.id list -> Blast.predicate -> Blast.expr -> Blast.expr
val mk_ExprLambda :
  Blast.id list -> Blast.predicate -> Blast.expr -> Blast.expr
val mk_expr : 'a -> 'a
val mk_SeqEnum : Blast.expr list -> Blast.exprSeq
val mk_SeqEmpty : Blast.exprSeq
val mk_exprSeq : 'a -> 'a
val mk_SetPredefined : Blast.setName -> Blast.exprSet
val mk_SetEnum : Blast.expr list -> Blast.exprSet
val mk_SetCompr : Blast.expr list -> Blast.exprSet
val mk_SetComprPred : Blast.id list -> Blast.predicate -> Blast.exprSet
val mk_SetEmpty : Blast.exprSet
val mk_SetUnionQ :
  Blast.id list -> Blast.predicate -> Blast.expr -> Blast.exprSet
val mk_SetInterQ :
  Blast.id list -> Blast.predicate -> Blast.expr -> Blast.exprSet
val mk_exprSet : 'a -> 'a
val mk_NAT : Blast.setName
val mk_NATURAL : Blast.setName
val mk_NAT1 : Blast.setName
val mk_NATURAL1 : Blast.setName
val mk_INT : Blast.setName
val mk_INTEGER : Blast.setName
val mk_STRING : Blast.setName
val mk_BOOL : Blast.setName
val mk_setName : 'a -> 'a
val mk_TrueConstant : Blast.boolConstant
val mk_FalseConstant : Blast.boolConstant
val mk_boolConstant : 'a -> 'a
val mk_MinNumber : Blast.number
val mk_Number : int32 -> Blast.number
val mk_MaxNumber : Blast.number
val mk_number : 'a -> 'a
val mk_SubstOperCall :
  Blast.id list -> Blast.id -> Blast.expr list -> Blast.substitution
val mk_SubstBlock : Blast.substitution -> Blast.substitution
val mk_SubstPrecondition :
  Blast.predicate -> Blast.substitution -> Blast.substitution
val mk_SubstAssertion :
  Blast.predicate -> Blast.substitution -> Blast.substitution
val mk_SubstChoice : Blast.substitution list -> Blast.substitution
val mk_SubstIf :
  (Blast.predicate * Blast.substitution) list ->
  Blast.substitution option -> Blast.substitution
val mk_SubstSelect :
  (Blast.predicate * Blast.substitution) list ->
  Blast.substitution option -> Blast.substitution
val mk_SubstCase :
  Blast.expr ->
  (Blast.expr list * Blast.substitution) list ->
  Blast.substitution option -> Blast.substitution
val mk_SubstAny :
  Blast.id list ->
  Blast.predicate -> Blast.substitution -> Blast.substitution
val mk_SubstLet :
  Blast.id list ->
  Blast.predicate -> Blast.substitution -> Blast.substitution
val mk_SubstVar : Blast.id list -> Blast.substitution -> Blast.substitution
val mk_SubstWhile :
  Blast.predicate ->
  Blast.substitution -> Blast.expr -> Blast.predicate -> Blast.substitution
val mk_SubstSkip : Blast.substitution
val mk_SubstSequence :
  Blast.substitution -> Blast.substitution -> Blast.substitution
val mk_SubstParallel :
  Blast.substitution -> Blast.substitution -> Blast.substitution
val mk_SubstSetEqualIds :
  Blast.id list -> Blast.expr list -> Blast.substitution
val mk_SubstSetEqualFun :
  Blast.expr -> Blast.expr list -> Blast.expr -> Blast.substitution
val mk_SubstBecomeSuch :
  Blast.id list -> Blast.predicate -> Blast.substitution
val mk_SubstSetIn : Blast.id list -> Blast.expr -> Blast.substitution
val mk_SubstInstanciation :
  Blast.id list ->
  Blast.expr list -> Blast.substitution -> Blast.substitution
val mk_substitution : 'a -> 'a
val mk_ids : 'a -> 'a
val mk_IdTy : Blast.id -> Blast.type_B -> Blast.id
val mk_id : 'a -> 'a
val mk_path : string -> Modules.path
val mk_Id : string -> Blast.id
val mk_PredTrue : unit -> Blast.predicate
val mk_PredIn : Blast.expr -> Blast.expr -> Blast.predicate
val mk_PredNotIn : Blast.expr -> Blast.expr -> Blast.predicate
val mk_Disjunction : Blast.predicate list -> Blast.predicate
val mk_Conjunction : Blast.predicate list -> Blast.predicate
val mkSet : Blast.expr list -> Blast.expr
val mk_SubstSequence_from_list :
  Blast.substitution list -> Blast.substitution
val mk_SubstParallel_from_list :
  Blast.substitution list -> Blast.substitution
val mk_SubstSelectbasic :
  Blast.predicate -> Blast.substitution -> Blast.substitution
