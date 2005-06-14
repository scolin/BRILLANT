type bop2 = 
  | Ou 
  | And 
  | Implies
  | Equiv
  | Equal
  | NotEqual
  | Less 
  | LessEqual 
  | Greater 
  | GreaterEqual 
  | SubSet
  | NotSubSet
  | StrictSubSet
  | NotStrictSubSet
  | In
  | NotIn
and
   op1 =
  | Closure 
  | ClosureOne 
  | Cod 
  | Perm
  | Min
  | Max
  | Card
  | Pow
  | PowOne
  | Fin
  | FinOne
  | Identity
  | Dom
  | Ran
  | UnionGen
  | InterGen
  | Seq
  | SeqOne
  | ISeq
  | ISeqOne
  | Size
  | First
  | Last
  | Front
  | Tail
  | Rev
  | Conc
  | RelFnc
  | FncRel
  | Tree
  | Btree
  | Left
  | Right
  | Infix
  | Top
  | Sons
  | Prefix
  | Postfix
  | SizeT
  | Mirror
  | Bool
  | Pred
  | Succ
  | Tilde
  | UMinus
and
   op2 = 
    Minus 
  | Puissance
  | Mul
  | Div
  | Mod
  | Plus 
  | NatSetRange  
  | CartesianProd
  | PartialFunc
  | TotalFunc
  | PartialInj
  | TotalInj
  | PartialSurj
  | TotalSurj
  | PartialBij
  | TotalBij      
  | OverRideFwd
  | OverRideBck	      
  | AppendSeq
  | PrependSeq
  | PrefixSeq
  | SuffixSeq
  | ConcatSeq      
  | DomRestrict
  | RanRestrict
  | DomSubstract
  | RanSubstract
  | InterSets
  | UnionSets
  | SetMinus
  | RelProd
  | ParallelComp
  | Image
  | Prj1
  | Prj2
  | Rank
  | Father
  | SubTree
  | Arity
and
   id = Id of int
and
   ids = id list
and 
    recordsItem = 
    id * expr 
and 
    exprRecords = 	
   | RecordsWithField of recordsItem list
   | Records of expr list 
   | RecordsAccess of expr * id
and
    exprSeq = 
   | SeqEnum of expr list 
   | SeqEmpty
and 
    exprSet = 
   | SetEmpty
   | SetPredefined of setName
   | SetEnum of expr list 
   | SetCompr of expr list
   | SetComprPred of ids * predicate 
   | SetUnionQ of ids * predicate * expr 
   | SetInterQ of ids * predicate * expr 
 and
    setName =     
   | NAT
   | NATURAL
   | NAT1
   | NATURAL1
   | INTEGER
   | INT
   | STRING
   | BOOL
 and
    boolConstant = 
     TrueConstant
   | FalseConstant
 and
    number =  
   | MinNumber
   | Number of int
   | MaxNumber 
 and
    predicate =
     PredParen of predicate
   | PredNegation of predicate
   | PredExists of ids * predicate
   | PredForAll of ids * predicate
   | PredBin of bop2 * predicate * predicate
   | PredAtom of bop2 * expr * expr 
   | PredCall of id * expr list	 
   | SubstApply of substitution * predicate 
and
    substitution =
   | SubstOperCall of ids * id * expr list
   | SubstPost of substitution * predicate
   | SubstBlock of substitution 
   | SubstPrecondition of predicate * substitution
   | SubstAssertion of predicate * substitution 
   | SubstChoice of substitution list
   | SubstIf of (predicate * substitution) list * substitution option
   | SubstSelect of (predicate * substitution) list * substitution option
   | SubstCase of expr * (expr list * substitution) list * substitution option
   | SubstAny of ids * predicate * substitution 
   | SubstLet of ids * predicate * substitution 
   | SubstVar of ids * substitution 
   | SubstWhile of predicate * substitution * expr * predicate
   | SubstSkip
   | SubstSequence of substitution * substitution 
   | SubstParallel of substitution * substitution 
   | SubstBecomeSuch of ids * predicate
   | SubstSetEqualIds of ids * expr list
   | SubstSetEqualFun of expr * expr list * expr
   | SubstSetEqualRecords of exprRecords * expr
   | SubstSetIn of ids * expr  
   | SubstInstanciation of ids * expr list * substitution
and
    expr =	
   | ExprParen of expr
   | ExprId of id
   | ExprFunCall of expr * expr list
   | ExprBin of op2 * expr * expr 
   | ExprUn  of op1 * expr
   | ExprSeq of exprSeq 
   | ExprSet of exprSet 
   | RelSet of expr * expr 
   | RelSeqComp of expr * expr
   | ExprNumber of number 
   | ExprString of string 
   | ExprRecords of exprRecords 
   | ExprNuplet of expr list 
   | ExprSIGMA of ids * predicate * expr
   | ExprPI of ids * predicate * expr
   | ExprLambda of ids * predicate * expr
   | ExprBool of predicate
   | ExprBoolConstant of boolConstant


val bxml2blast: string -> substitution
