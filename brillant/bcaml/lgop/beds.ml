(* 
 Traitement des expressions dépourvues de sens
 Référence principale : thèse de Lilian Burdy (mai 2000)
*)

open Gsl_adt

open Blast_lib2

(* 
   Constructeurs "utilitaires" à rassembler dans une API ...  Blast_lib2 ?
   Ne devraient pas être ici ...
   On ne devrait pas voir Bbop. et Blast.
 *)
  
let mk_Idvar =
  Blast.ExprId ( Blast.Id "t")
        
let mk_Seq s =
  Blast.ExprUn ( Bbop.Seq , s )
    
let mk_In var expr =
  Blast.PredAtom (Bbop.In, var , expr)

let mk_PredIn var expr =
  Blast.PredAtom (Bbop.In, var , expr)
    
let mkTrue = 
  Blast.ExprBool(Blast.TrueConstant) 
    
    
let mkPredBin op x y = Blast.PredBin (op , x, y)
    
let mk_PredAnd x y =  Blast_lib2.mk_PredBin Bbop.And x  y

let mk_PredImplies x y =  Blast_lib2.mk_PredBin Bbop.Implies x  y

    
    
(* \section{$\Delta$E : Bonne définition des expressions} *)
let rec deltaE expr = 
  match expr with
    Blast.ExprPred p -> (Blast.ExprPred(deltaP p))
	
  | Blast.ExprParen e -> deltaE e
  | Blast.ExprBin (op2 , expr1 , expr2) ->
      (
       match op2 with
       | Bbop.Minus ->  mkTrue
       | Bbop.NatSetRange->  mkTrue
       | Bbop.Puissance->  mkTrue
       | Bbop.Mul->  mkTrue
       | Bbop.Div->  mkTrue
       | Bbop.Mod->  mkTrue
       | Bbop.Plus ->  mkTrue
       | Bbop.PartialFunc->  mkTrue
       | Bbop.TotalFunc->  mkTrue
       | Bbop.PartialInj->  mkTrue
       | Bbop.TotalInj->  mkTrue
       | Bbop.PartialSurj->  mkTrue
       | Bbop.TotalSurj->  mkTrue
       | Bbop.PartialBij->  mkTrue
       | Bbop.TotalBij->  mkTrue
             
       | Bbop.OverRideFwd->  mkTrue
       | Bbop.OverRideBck->  mkTrue	
             
       | Bbop.AppendSeq->  mkTrue
       | Bbop.PrependSeq->  mkTrue
       | Bbop.PrefixSeq->  mkTrue
       | Bbop.SuffixSeq->  mkTrue
       | Bbop.ConcatSeq->  
	   let e1 = mk_In expr1 (mk_Seq (mk_Idvar)) in
	   let e2 =  mk_In expr2  (mk_Seq (mk_Idvar)) in
	   Blast.ExprPred ( mk_PredAnd e1 e2 )
             
       | Bbop.DomRestrict->  mkTrue
       | Bbop.RanRestrict->  mkTrue
       | Bbop.DomSubstract->  mkTrue
       | Bbop.RanSubstract->  mkTrue
             
       | Bbop.InterSets->  mkTrue
       | Bbop.UnionSets->  mkTrue
             
       | Bbop.RelProd->  mkTrue
       | Bbop.ParallelComp->  mkTrue
      )
  | Blast.ExprUn (op1 , expr) 
    -> (
      match op1 with 
      | Bbop.Closure ->  mkTrue 
      | Bbop.ClosureOne ->  mkTrue 
      | Bbop.Cod ->  mkTrue
      | Bbop.Perm ->
	  mk_ExprPred (mk_PredIn expr (Blast.ExprUn(Bbop.Fin , mk_INTEGER )))
      | Bbop.Min ->  mkTrue
      | Bbop.Max ->  mkTrue
      | Bbop.Card ->  mkTrue
      | Bbop.Pow ->  mkTrue
      | Bbop.PowOne ->  mkTrue
      | Bbop.Fin ->  mkTrue
      | Bbop.FinOne ->  mkTrue
      | Bbop.Identity ->  mkTrue
      | Bbop.Dom ->  mkTrue
      | Bbop.Ran ->  mkTrue
      | Bbop.Union ->  mkTrue
      | Bbop.Inter ->  mkTrue
      | Bbop.Seq ->  mkTrue
      | Bbop.SeqOne ->  mkTrue
      | Bbop.ISeq ->  mkTrue
      | Bbop.ISeqOne ->  mkTrue
      | Bbop.Size ->   mk_In  expr (mk_Seq mk_Idvar)
      | Bbop.First ->  mk_In  expr (mk_Seq mk_Idvar)
      | Bbop.Last ->   mk_In  expr (mk_Seq mk_Idvar)
      | Bbop.Front ->  mk_In  expr (mk_Seq mk_Idvar)
      | Bbop.Tail ->   mk_In  expr (mk_Seq mk_Idvar)
      | Bbop.Rev ->    mk_In  expr (mk_Seq mk_Idvar)
      | Bbop.Conc ->   mk_In  expr (mk_Seq (mk_Seq mk_Idvar))
      | Bbop.RelFnc ->  mkTrue
      | Bbop.FncRel ->  mkTrue
      | Bbop.Prj1 ->  mkTrue
      | Bbop.Prj2 ->  mkTrue
      | Bbop.Bool ->  mkTrue
      | Bbop.Pred ->  mkTrue
      | Bbop.Succ ->  mkTrue
      | Bbop.Tilde ->  mkTrue
      | Bbop.UMinus ->  mkTrue
     )
(*
   | Substitution of substitution  
   | ExprId of id
   | ExprFunCall of funCall
   | ExprSequence  
   | ExprFunc of exprFunc 
   | ExprSeq of exprSeq 
   | ExprSet of exprSet 
   | RelSet of expr * expr 
   | RelSeqComp of expr * expr
   | ExprNumber of number 
   | ExprBool of boolConstant
   | ExprString of string 
   | ExprRecords of exprRecords 
   | ExprPred of predicate 
   | ExprNuplet of expr list 
   | ExprSIGMA of ids * expr * expr
   | ExprPI of ids * expr * expr
 *)      
  |  _ ->  mkTrue
	
and 

(* \section{$\Delta$P : Bonne définition des prédicats} *)
    
    deltaP pred = 
  match pred with 
    Blast.PredParen(Blast.ExprPred pred) 
    -> deltaP pred
  | Blast.PredNegation(Blast.ExprPred pred) 
    -> deltaP pred
  | Blast.PredExists(ids,Blast.ExprPred pred) 
    -> Blast.PredForAll(ids,Beds_lib.mk_pred_to_expr(deltaP pred))
  | Blast.PredForAll(ids,Blast.ExprPred pred) 
    -> Blast.PredForAll(ids,Beds_lib.mk_pred_to_expr(deltaP pred))        
	
  | Blast.PredIn (expr1,expr2) -> 
      mk_PredAnd 
	(deltaE expr1) 
	(deltaE expr2)
  | Blast.PredNotIn (expr1,expr2) -> 
      mk_PredAnd 
	(deltaE expr1) 
	(deltaE expr2)
  | Blast.PredBin (op,expr1,expr2) ->
      (
       match op with
       | Bbop.And -> 
	   let e1 = deltaE expr1 in
	   let e2 = mk_ExprPred (mk_PredImplies expr1 (deltaE expr2)) in
	   mk_PredAnd e1 e2
       | Bbop.Ou -> 
	   Blast.PredBin(Bbop.And,
			 (deltaE expr1),
			 Blast.ExprPred(
			 Blast.PredBin(Bbop.Implies,
				       Blast.ExprPred(Blast.PredNegation(expr1)),
				       (deltaE expr2))))
       | Bbop.Implies -> 
	   Blast.PredBin(Bbop.And,(deltaE expr1),
			 Blast.ExprPred(
			 Blast.PredBin(Bbop.Implies,expr1,(deltaE expr2))))
       | Bbop.Equiv -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.Equal -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.NotEqual -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.Less -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.LessEqual-> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.Greater -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.GreaterEqual -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.SubSet -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.NotSubSet -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.StrictSubSet -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2
       | Bbop.NotStrictSubSet -> 
	   let e1 = deltaE expr1 in
	   let e2 = deltaE expr2 in  mk_PredAnd e1 e2

      )
  | _ -> pred
	
	
(* \section{$\Delta$S : Bonne définition des substitutions} *)
(*i 4.2.4 p93 définition 4.17 i*)
(*
	
let rec deltaS subst = 
  match subst with
    Gsl_affect(id,expr) -> deltaE (expr)
  | Gsl_precondition(expr,gsl) -> 
      mkPredAnd
	(deltaP expr)
	(mkPredImplies  expr    (deltaS gsl) )
	
  | Gsl_bChoice(gsl1,gsl2) -> mkPredAnd (deltaS gsl1) (deltaS gsl2)
  | Gsl_guard(expr,gsl) -> mkPredAnd (deltaP expr) (mkPredImplies expr (deltaS gsl) ) 
  | Gsl_uChoice(ids,gsl) -> mkPredForAll ids  (deltaS gsl)
  | Gsl_parallel(gsl1,gsl2) -> mkPredAnd (deltaS gsl1) (deltaS gsl2)
  | Gsl_sequence(Gsl_parallel(gsl1,gsl2),gsl3) 
    -> 
      let s1 = Gsl_sequence(gsl1,gsl3) in
      let s2 = Gsl_sequence(gsl2,gsl3) in
      mkPredAnd ( deltaS  s1)  ( deltaS s2 )
  | Gsl_sequence(Gsl_affect(id,expr),gsl) -> 
      let p1 = deltaE expr in 		
      let p2 = Gsl.apply (Gsl_affect(id,expr)) (deltaS gsl) in
      (mkPredAnd p1 p2)
  | Gsl_sequence(gsl1,gsl2) -> mkPredFalse ()
  | Gsl_while(exprP,gslS,exprI,exprV) -> mkPredFalse()
  | Gsl_skip -> mkPredTrue ()
	;;
	*)
	
let genere_eds filename =
  Beds_lib.eds_INVARIANT deltaE filename
    
    
    
