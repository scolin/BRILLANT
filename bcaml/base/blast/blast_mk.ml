(* $Id$ *)

open Blast
open Modules

let mk_Machine _x1 _x2 = Machine(_x1, _x2)
let mk_Refinement _x1 _x2 _x3 = Refinement(_x1, _x2, _x3)
let mk_Implementation _x1 _x2 _x3 = Implementation(_x1, _x2, _x3)
let mk_EmptyTree = EmptyTree
let mk_amn _x = _x

let mk_head _x1 _x2 = (_x1, _x2)

let mk_Definitions _x1 = Definitions(_x1)
let mk_Constraints _x1 = Constraints(_x1)
let mk_Invariant _x1 = Invariant(_x1)
let mk_Variant _x1 = Variant(_x1)
let mk_Sets _x1 = Sets(_x1)
let mk_Initialisation _x1 = Initialisation(_x1)
let mk_ConstantsConcrete _x1 = ConstantsConcrete(_x1)
let mk_ConstantsAbstract _x1 = ConstantsAbstract(_x1)
let mk_ConstantsHidden _x1 = ConstantsHidden(_x1)
let mk_Properties _x1 = Properties(_x1)
let mk_Values _x1 = Values(_x1)
let mk_VariablesConcrete _x1 = VariablesConcrete(_x1)
let mk_VariablesAbstract _x1 = VariablesAbstract(_x1)
let mk_VariablesHidden _x1 = VariablesHidden(_x1)
let mk_Promotes _x1 = Promotes(_x1)
let mk_Assertions _x1 = Assertions(_x1)
let mk_LocalOperations _x1 = LocalOperations(_x1)
let mk_Operations _x1 = Operations(_x1)
let mk_Sees _x1 = Sees(_x1)
let mk_Uses _x1 = Uses(_x1)
let mk_Extends _x1 = Extends(_x1)
let mk_Includes _x1 = Includes(_x1)
let mk_Imports _x1 = Imports(_x1)
let mk_clause _x = _x

let mk_Def _x1 _x2 _x3 = Def(_x1, _x2, _x3)
let mk_FileDef _x1 = FileDef(_x1)
let mk_def _x = _x

let mk_ExprDefBody _x1 = ExprDefBody(_x1)
let mk_SubstDefBody _x1 = SubstDefBody(_x1)
let mk_PredDefBody _x1 = PredDefBody(_x1)
let mk_defBody _x = _x

let mk_SetAbstDec _x1 = SetAbstDec(_x1)
let mk_SetEnumDec _x1 _x2 = SetEnumDec(_x1, _x2)
(*MG let mk_SetRecordsDec _x1 _x2 = SetRecordsDec(_x1, _x2) *)
let mk_set _x = _x

let mk_instance _x1 _x2 = (_x1, _x2)

let mk_TypeNatSetRange _x1 _x2 = TypeNatSetRange(_x1, _x2)
let mk_TypeIdentifier _x1 = TypeIdentifier(_x1)
let mk_TypeBaseSet _x1 = TypeBaseSet(_x1)
let mk_TypePFun _x1 _x2 = TypePFun(_x1, _x2)
let mk_TypeProd _x1 _x2 = TypeProd(_x1, _x2)
let mk_TypeSequence _x1 = TypeSequence(_x1)
let mk_TypePowerset _x1 = TypePowerset(_x1)
let mk_Untyped = Untyped
let mk_type_B _x = _x

let mk_field _x1 _x2 = (_x1, _x2)

let mk_PredParen _x1 = PredParen(_x1)
let mk_PredNegation _x1 = PredNegation(_x1)
let mk_PredExists _x1 _x2 = PredExists(_x1, _x2)
let mk_PredForAll _x1 _x2 = PredForAll(_x1, _x2)
let mk_PredBin _x1 _x2 _x3 = PredBin(_x1, _x2, _x3)
let mk_PredAtom _x1 _x2 _x3 = PredAtom(_x1, _x2, _x3)
let mk_PredCall _x1 _x2 = PredCall(_x1, _x2)
let mk_SubstApply _x1 _x2 = SubstApply(_x1, _x2)
let mk_predicate _x = _x

let mk_operation _x1 _x2 _x3 _x4 = (_x1, _x2, _x3, _x4)

let mk_ExprParen _x1 = ExprParen(_x1)
let mk_ExprId _x1 = ExprId(_x1)
let mk_ExprFunCall _x1 _x2 = ExprFunCall(_x1, _x2)
let mk_ExprBin _x1 _x2 _x3 = ExprBin(_x1, _x2, _x3)
let mk_ExprUn _x1 _x2 = ExprUn(_x1, _x2)
let mk_ExprSeq _x1 = ExprSeq(_x1)
let mk_ExprSet _x1 = ExprSet(_x1)
let mk_RelSet _x1 _x2 = RelSet(_x1, _x2)
let mk_RelSeqComp _x1 _x2 = RelSeqComp(_x1,_x2)
let mk_ExprNumber _x1 = ExprNumber(_x1)
let mk_ExprBool _x1 = ExprBool(_x1)
let mk_ExprBoolConstant _x1 = ExprBoolConstant(_x1)
let mk_ExprString _x1 = ExprString(_x1)
(*MG let mk_ExprRecords _x1 = ExprRecords(_x1) *)
let mk_ExprNuplet _x1 = ExprNuplet(_x1)
let mk_ExprSIGMA _x1 _x2 _x3 = ExprSIGMA(_x1, _x2, _x3)
let mk_ExprPI _x1 _x2 _x3 = ExprPI(_x1, _x2, _x3)
let mk_ExprLambda _x1 _x2 _x3 = ExprLambda(_x1, _x2, _x3)
let mk_expr _x = _x

(*MG let mk_RecordsWithField _x1 = RecordsWithField(_x1) 
let mk_Records _x1 = Records(_x1)
let mk_RecordsAccess _x1 _x2 = RecordsAccess(_x1, _x2)
let mk_exprRecords _x = _x

let mk_recordsItem _x1 _x2 = (_x1, _x2)
*)
let mk_SeqEnum _x1 = SeqEnum(_x1)
let mk_SeqEmpty = SeqEmpty
let mk_exprSeq _x = _x

(* let mk_predTyping _x1 _x2 = (_x1, _x2) *)

let mk_SetPredefined _x1 = SetPredefined(_x1)
let mk_SetEnum _x1 = SetEnum(_x1)
let mk_SetCompr _x1 = SetCompr(_x1)
let mk_SetComprPred _x1 _x2 = SetComprPred(_x1, _x2)
let mk_SetEmpty = SetEmpty
let mk_SetUnionQ _x1 _x2 _x3 = SetUnionQ(_x1, _x2, _x3)
let mk_SetInterQ _x1 _x2 _x3 = SetInterQ(_x1, _x2, _x3)
let mk_exprSet _x = _x

let mk_NAT = NAT
let mk_NATURAL = NATURAL
let mk_NAT1 = NAT1
let mk_NATURAL1 = NATURAL1
let mk_INT = INT
let mk_INTEGER = INTEGER 
let mk_STRING = STRING
let mk_BOOL = BOOL
let mk_setName _x = _x

let mk_TrueConstant = TrueConstant
let mk_FalseConstant = FalseConstant
let mk_boolConstant _x = _x

let mk_MinNumber = MinNumber
let mk_Number _x1 = Number(_x1)
let mk_MaxNumber = MaxNumber
let mk_number _x = _x

(* MG *)
let mk_SubstOperCall _x1 _x2 _x3 = SubstOperCall(_x1, _x2, _x3) 
(* *)
let mk_SubstBlock _x1 = SubstBlock(_x1)
let mk_SubstPrecondition _x1 _x2 = SubstPrecondition(_x1, _x2)
let mk_SubstAssertion _x1 _x2 = SubstAssertion(_x1, _x2)
let mk_SubstChoice _x1 = SubstChoice(_x1)
let mk_SubstIf _x1 _x2 = SubstIf(_x1, _x2)
let mk_SubstSelect _x1 _x2 = SubstSelect(_x1, _x2)
let mk_SubstCase _x1 _x2 _x3 = SubstCase(_x1, _x2, _x3)
let mk_SubstAny _x1 _x2 _x3 = SubstAny(_x1, _x2, _x3)
let mk_SubstLet _x1 _x2 _x3 = SubstLet(_x1, _x2, _x3)
let mk_SubstVar _x1 _x2 = SubstVar(_x1, _x2)
let mk_SubstWhile _x1 _x2 _x3 _x4 = SubstWhile(_x1, _x2, _x3, _x4)
let mk_SubstSkip = SubstSkip
let mk_SubstSequence _x1 _x2 = SubstSequence(_x1, _x2)
let mk_SubstParallel _x1 _x2 = SubstParallel(_x1, _x2)
let mk_SubstSetEqualIds _x1 _x2 = SubstSetEqualIds(_x1, _x2)
(* MG *)
let mk_SubstSetEqualFun _x1 _x2 _x3 = SubstSetEqualFun(_x1, _x2, _x3)
(*MG  
let mk_SubstSetEqualRecords _x1 _x2 = SubstSetEqualRecords(_x1, _x2)
*)
let mk_SubstBecomeSuch _x1 _x2 = SubstBecomeSuch(_x1, _x2)
let mk_SubstSetIn _x1 _x2 = SubstSetIn(_x1, _x2)
let mk_SubstInstanciation _x1 _x2 _x3 = SubstInstanciation(_x1, _x2, _x3)
let mk_substitution _x = _x

let mk_ids _x1 = (_x1)
let mk_IdTy _x1 _x2 = IdTy(_x1, _x2)
let mk_id _x = _x


let mk_path _x1 = 
  let strlist = List.rev (Str.split (Str.regexp "\\.") _x1)
  in
  let rec list_to_path stringlist =
    match stringlist with
      [] -> raise (Invalid_argument "mk_path s : s should be a non empty string")
    | [s] -> Pident(Ident.create s)
    | s::t -> Pdot((list_to_path t),s)
  in
  list_to_path strlist

(* SC: Ca jure un peu, quand même... *)
(* VS: CDuce integration *)
let mk_Id _x1 = Id(mk_path _x1)
(* *)

(* let mk_Id _x1 = Id(_x1) *)

(* Now some more complex constructors *)

(* Predicates *)

let mk_PredTrue () = 
(* let alone_exprid=mk_ExprId(mk_Id "x") in  *)
  let alone_exprid=mk_ExprNumber (mk_Number(1l)) in 
  PredAtom(Bbop.Equal, alone_exprid, alone_exprid)

let mk_PredIn vars set= (mk_PredAtom Bbop.In vars set)

let mk_PredNotIn vars set= (mk_PredAtom Bbop.NotIn vars set)


let rec mk_Disjunction predlist=
  match predlist with
  | phead::ptail -> 
      begin
        try
          mk_PredBin Bbop.Ou phead (mk_Disjunction ptail)
        with
        | (Invalid_argument "mk_Disjunction") -> phead
      end
  | [] -> raise (Invalid_argument "mk_Disjunction")
	
	
let rec mk_Conjunction predlist=
  match predlist with
  | phead::ptail -> 
      begin
        try
          mk_PredBin Bbop.And phead (mk_Conjunction ptail)
        with
        | (Invalid_argument "mk_Conjunction") -> phead
      end
  | [] -> raise (Invalid_argument "mk_Conjunction")


(* Sets *)
(* SC: changer le nom *)
let mkSet constlist=
  ExprSet(SetEnum(constlist))


(* Substitutions *)

let mk_SubstSequence_from_list substlist=
  
  let rec mkSSfl sl=
    match sl with
    | [] -> raise Not_found
    | subst::sltail ->
	try mk_SubstSequence subst (mkSSfl sltail) with
	  Not_found -> subst
  in

  try mkSSfl substlist with
    Not_found -> raise (Invalid_argument "mk_SubstSequence_from_list")



let mk_SubstParallel_from_list substlist=
  
  let rec mkSPfl sl=
    match sl with
    | [] -> raise Not_found
    | subst::sltail ->
	try mk_SubstParallel subst (mkSPfl sltail) with
	  Not_found -> subst
  in

  try mkSPfl substlist with
    Not_found -> raise (Invalid_argument "mkSubstParallel_from_list")


let mk_SubstSelectbasic cond subst=
  mk_SubstSelect [(cond, subst)] None
