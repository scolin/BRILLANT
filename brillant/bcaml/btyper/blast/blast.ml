(*************************************************************)
(*                PROJET BCAML                               *)
(*                                                           *)
(* http://www3.inrets.fr/Public/ESTAS/Mariano.Georges/Bcaml/ *)
(*                                                           *)
(*                   IRIT                                    *)
(*                                                           *)
(*   source genere le 14-05-2001  09:04:43                   *)
(*************************************************************)

type amn =
    Machine of head * clause list
  | Refinement of head * clause list
  | Implementation of head * clause list
  | EmptyTree
and head =
    id * ids
and clause =
    Definitions of def list
  | Constraints of predicate
  | Invariant of predicate
  | Sets of set list
  | Initialisation of substitution
  | ConstantsConcrete of ids
  | ConstantsAbstract of ids
  | ConstantsHidden of ids
  | Properties of predicate
  | Values of (id * expr) list
  | VariablesConcrete of ids
  | VariablesAbstract of ids
  | VariablesHidden of ids
  | Promotes of ids
  | Assertions of predicate list
  | Operations of operation list
  | Sees of ids
  | Uses of ids
  | Extends of instance list
  | Includes of instance list
  | Imports of instance list
  | Refines of id
and def =
    Def of id * ids * defBody
  | FileDef of string
and defBody =
    PredDefBody of predicate
  | ExprDefBody of expr
  | SubstDefBody of substitution
and set =
    SetAbstDec of id
  | SetEnumDec of id * ids
  | SetRecordsDec of id * recordsItem list
and instance =
    id * expr list
and type_B =
    TypeNatSetRange of expr * expr
  | PredType of expr
  | RecordsType of field list
  | TypeIdentifier of id
  | PFunType of type_B * type_B
  | FunType of type_B * type_B
  | ProdType of type_B * type_B
  | Sequence of type_B
  | SubType of type_B * expr
  | Fin of type_B
  | Untyped
and field =
    id * type_B
and predicate =
    PredParen of predicate
  | PredNegation of predicate
  | PredExists of id list * predicate
  | PredForAll of id list * predicate
  | PredBin of Bbop.bop2 * predicate * predicate
  | PredAtom of Bbop.bop2 * expr * expr
and operation =
    id * ids * ids * substitution
and expr =
    ExprSequence of expr * expr
  | ExprParen of expr
  | ExprId of id
  | ExprFunCall of expr * expr list
  | ExprBin of Bbop.op2 * expr * expr
  | ExprUn of Bbop.op1 * expr
  | ExprSeq of exprSeq
  | ExprSet of exprSet
  | RelSet of expr * expr
  | RelSeqComp of expr list
  | ExprNumber of number
  | ExprBool of bool
  | ExprString of string
  | ExprRecords of exprRecords
  | ExprPred of predicate
  | ExprNuplet of expr list
  | ExprSIGMA of id list * predicate * expr
  | ExprPI of id list * predicate * expr
  | ExprLambda of id list * predicate * expr
and exprRecords =
    RecordsWithField of recordsItem list
  | Records of expr list
  | RecordsAccess of expr * id
  | RecordsSet of recordsItem list
and recordsItem =
    id * expr
and exprSeq =
    SeqEnum of expr list
  | SeqEmpty
and exprSet =
    SetRange of expr * expr
  | SetEnum of expr list
  | SetCompr of expr list
  | SetComprPred of id list * predicate
  | SetEmpty
  | SetUnionQuantify of id list * predicate * expr
  | SetInterQuantify of id list * predicate * expr
and number =
    MinNumber
  | Number of int
  | MaxNumber
and substitution =
    SubstOperCall of ids * id * expr list
  | SubstBlock of substitution
  | SubstPrecondition of predicate * substitution
  | SubstAssertion of predicate * substitution
  | SubstChoice of substitution list
  | SubstIf of (predicate * substitution) list * substitution option
  | SubstSelect of (predicate * substitution) list * substitution option
  | SubstCase of expr * (expr list * substitution) list * substitution option
  | SubstAny of id list * predicate * substitution
  | SubstLet of id list * predicate * substitution
  | SubstVar of id list * substitution
  | SubstWhile of predicate * substitution * expr * predicate
  | SubstSkip
  | SubstSequence of substitution * substitution
  | SubstParallel of substitution * substitution
  | SubstSetEqualIds of ids * expr list
  | SubstSetEqualFun of expr * expr list * expr
  | SubstSetEqualRecords of exprRecords * expr
  | SubstBecomeSuch of ids * predicate
  | SubstSetIn of ids * expr
and ids =
    id list
and origine =
    Local
  | Remote of (string * string) list
  | OrgRefine of string * (string * string) list
  | Prefix of string list
and id =
    Id of origine * string * type_B option * Bbop.kind
