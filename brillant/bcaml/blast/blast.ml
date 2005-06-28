(* $Id$ *)

(*
  Abstract Syntax Tree for the B Language (BLAST)
  
  Georges Mariano <georges.mariano@inrets.fr>
  Dorian Petit <dorian.petit@inrets.fr>
  Copyright 2000,2001,2002,2003 -- INRETS-ESTAS

  Mamoun Filali <mamoun.filali@irit.fr>
  Copyright 2000,2001 -- IRIT
*)

exception Parse_error of int * string

    
(* \blastsec{Abstract Machine Components}  *)
(* \MRB{7.1} *)
type amn = 			
  | Machine of head * clause list
  | Refinement of head * id * clause list  
  | Implementation of head * id * clause list 
  | EmptyTree
and 
      head = id * ids
and
      
(* 
\blastsec{Clauses}  
   
   \MRB{7.1} 
   \MRB{7.3} 
   \MRB{7.4} 
*)
      clause = 
  | Definitions of def list
  | Constraints of predicate
  | Invariant of predicate
  | Variant of expr
  | Sets  of set list
  | Initialisation of substitution
  | ConstantsConcrete of id list
  | ConstantsAbstract of id list 
  | ConstantsHidden of id list
  | Properties of predicate
  | Values of (id * expr) list
  | VariablesConcrete of id list
  | VariablesAbstract of id list
  | VariablesHidden of id list
  | Promotes of id list 
  | Assertions of predicate list
  | Operations of operation list 
(*MG  | Events of event list  *)
  | Sees of id list 
  | Uses of id list 
  | Extends of instance list
  | Includes of instance list
  | Imports of instance list
        
and 

(* \blastsec{Definitions} *)
      def = 
  | Def of id * id list * defBody 
  | FileDef of string
and 
      
(* 
   \textbf{In the current grammar, definitions bodies are restricted to
   well defined syntactic entities.}
*)
      defBody = 
  | PredDefBody of predicate
  | ExprDefBody of expr
  | SubstDefBody of substitution
and

(* \blastsubsec{Sets} *)
      set = 
  | SetAbstDec of id
  | SetEnumDec of id * id list  
(*MG  | SetRecordsDec of id * recordsItem list *)
and
      instance = id * expr list 
and 
      
      
(*\blastsubsec{B Types}\label{GA-type_B}
   \MRB{3.2} 
*)
      type_B =  
  | TypeNatSetRange of expr * expr
  | PredType of expr
(*MG  | RecordsType of field list *)
  | TypeIdentifier of id
  | PFunType of type_B * type_B 
  | FunType of type_B * type_B 
  | ProdType of type_B * type_B 
  | Sequence of type_B 
  | SubType of type_B * expr
  | Fin_B of type_B 
  | Untyped 
and
      field = id * type_B  
and

(* \blastsec{Predicates}\label{sec:GA-predicate} \MRB{4} *)
   predicate =
     PredParen of predicate
   | PredNegation of predicate
   | PredExists of id list * predicate
   | PredForAll of id list * predicate

(*\blastsubsec{Binary predicates}\label{GA-PredBin} *)
   | PredBin of Bbop.bop2 * predicate * predicate

(*\blastsubsec{Atomic predicates}\label{GA-PredAtom} *)
   | PredAtom of Bbop.bop2 * expr * expr 

(*\blastsubsec{Definition Call}\label{GA-PredCall} *)
   | PredCall of id * expr list	 

   | SubstApply of substitution * predicate 

 and

(* \blastsec{Operations}\label{sec:GA-Oper} \MRB{5} *)
   operation = id * id list * id list * substitution
 and

(*MG  \blastsec{Events}\label{sec:GA-event}  
   event = id * id list * substitution
 and
  
 event_body = 
   | SubstBlock
   | SubstPost
   | SubstSelect
   | SubstAny
and
*)

(* \blastsec{Expressions}\label{sec:GA-expr} \MRB{5} *)
   expr =	
   | ExprParen of expr
(*MG
   | ExprSequence of expr * expr 
*)
   | ExprId of id
   | ExprFunCall of expr * expr list
   | ExprBin of Bbop.op2 * expr * expr 
   | ExprUn  of Bbop.op1 * expr
   | ExprSeq of exprSeq 
   | ExprSet of exprSet 
   | RelSet of expr * expr 
   | RelSeqComp of expr * expr
   | ExprNumber of number 
   | ExprString of string 
(*Mg   | ExprRecords of exprRecords  *)
   | ExprNuplet of expr list 
   | ExprSIGMA of id list * predicate * expr
   | ExprPI of id list * predicate * expr
   | ExprLambda of id list * predicate * expr
   | ExprBool of predicate (* bool() *) 
   | ExprBoolConstant of boolConstant

 and

(* 
\blastsubsec{FunCalls}\label{sec:GA-funCall} 
   FunCalls were introduced to match definitions calls which 
   have the syntactic form :
   $$ f(x, \ldots, y) $$
*)


(*MG \blastsubsec{Records}\label{sec:GA-exprRecords} 
   exprRecords = 	
   | RecordsWithField of recordsItem list
   | Records of expr list 
   | RecordsAccess of expr * id
 and 
   recordsItem = 
    id * expr 
 and
*)
(* \blastsubsec{Sequence expressions}\label{sec:GA-exprSeq} *)
    exprSeq = 
   | SeqEnum of expr list 
   | SeqEmpty

 and 
      
(* \blastsubsec{Set expressions}\label{sec:GA-exprSet} *)
      exprSet = 
   | SetEmpty
(*MG
   | SetRange of expr * expr 
*)
   | SetPredefined of setName
   | SetEnum of expr list 
   | SetCompr of expr list
   | SetComprPred of id list * predicate 
   | SetUnionQ of id list * predicate * expr 
   | SetInterQ of id list * predicate * expr 
 and

(* \blastsubsec{Predefined Sets}\label{sec:GA-setName} *)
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

(* \blastsubsec{Numbers}\label{sec:GA-number} *)
   number =  
   | MinNumber
   | Number of int
   | MaxNumber 
 and

(*\blastsec{Substitutions}\label{sec:GA-substitution} *)
   substitution =

(* \blastsubsec{OperationCall} *)
   | SubstOperCall of id list * id * expr list
	 
(* \blastsubsec{Postcondition} *)
   | SubstPost of substitution * predicate

(* \blastsubsec{Block} *)
   | SubstBlock of substitution 

(* \blastsubsec{Pre}\label{sec:GA-SubstPrecondition} *)
   | SubstPrecondition of predicate * substitution 

(* \blastsubsec{Assert}\label{sec:GA-SubstAssertion} *)
   | SubstAssertion of predicate * substitution 

(* \blastsubsec{Choice}\label{sec:GA-SubstChoice} *)
   | SubstChoice of substitution list

(* \blastsubsec{IfThenElse}\label{sec:GA-SubstIf} *)
   | SubstIf of (predicate * substitution) list * substitution option

(* \blastsubsec{Select}\label{sec:GA-SubstSelect} *)
   | SubstSelect of (predicate * substitution) list * substitution option

(* \blastsubsec{Case}\label{sec:GA-SubstCase} *)
   | SubstCase of expr * (expr list * substitution) list * substitution option

(* \blastsubsec{Any}\label{sec:GA-SubstAny} *)
   | SubstAny of id list * predicate * substitution 

(* \blastsubsec{Let}\label{sec:GA-SubstLet} *)
   | SubstLet of id list * predicate * substitution 

(* \blastsubsec{Var}\label{sec:GA-SubstVar} *)
   | SubstVar of id list * substitution 

(* \blastsubsec{While}\label{sec:GA-SubstWhile} *)
   | SubstWhile of predicate * substitution * expr * predicate

(* \blastsubsec{Skip}\label{sec:GA-SubstSkip} *)
   | SubstSkip

(* \blastsubsec{Sequence}\label{sec:GA-SubstSequence} *)
   | SubstSequence of substitution * substitution 

(* \blastsubsec{Parallel}\label{sec:GA-SubstParallel} *)
   | SubstParallel of substitution * substitution 

(* \blastsubsec{BecomeSuch}\label{sec:GA-SubstBecomSuch} *)
   | SubstBecomeSuch of id list * predicate

(* \blastsubsec{Others ;-)} *)
   | SubstSetEqualIds of id list * expr list 
   | SubstSetEqualFun of expr * expr list * expr
(*   | SubstSetEqualRecords of exprRecords * expr *)

   | SubstSetIn of id list * expr 
   
   | SubstInstanciation of id list * expr list * substitution

 and
   ids = id list
 and

(* \blastsubsec{Identifiers} *)
   id =
(* SC:bcg-integration
   | Id of string
   | Idrename of string * string
*)
(* VS:Cduce-integration
   | Id of Modules.path
   | IdTy of id * type_B*)
   | Id of string
   | IdTy of id * type_B

