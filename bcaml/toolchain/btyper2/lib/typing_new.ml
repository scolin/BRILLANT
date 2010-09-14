open Blast

type typing_env = {
  typed_machine: Blast.amn;
  typed_ids: (Modules.path * Blast.type_B) list
}


exception TypeError of type_B * type_B
exception BadApply of type_B * type_B
exception BadAssign of type_B
exception Undeclared of string * id
exception UntypedId of id
exception UnknownTyping
exception InternalError of expr
exception NotProduct of type_B
exception NotRelation of type_B
exception NotPowerSet of type_B
exception BadArity of string
exception InvalidApplication of string * type_B list
exception InvalidResult of substitution
exception InvalidRedefinition of id
exception SuperError

(* There shall be a lot of similarities with scoping *)

let value_of clause=
  match clause with
    | Definitions(_) -> 0 (* Definitions are broken anyway *)
    | Constraints(_) -> 1
    | Sees(_) -> 2
    | Includes(_) -> 3
    | Imports(_) -> 3
    | Promotes(_) -> 3
    | Extends(_) -> 3
    | Uses(_) -> 4
    | Sets(_) -> 5
    | ConstantsConcrete(_) -> 6
    | ConstantsAbstract(_) -> 6
    | ConstantsHidden(_) -> 6
    | Properties(_) -> 7
    | Values(_) -> 8
    | VariablesConcrete(_) -> 9
    | VariablesAbstract(_) -> 9
    | VariablesHidden(_) -> 9
    | Variant(_) -> 10
    | Invariant(_) -> 10
    | Assertions(_) -> 10
    | Initialisation(_) -> 11
    | Operations(_) -> 11




(* The initial reference is the BBook, for the algorithm. "given" is
   the appearance in given_types, the "x : S" constructs are in teh
   type_assocs association list

   The clauses are supposed to be in the right order.
*)

(*
  "Type synthesis in B and the translation of B to PVS" Bodeveix, Filali
  section 4.2
*)

let rec super ty =
  match ty with
    | TypeNatSetRange _ -> TypeBaseSet(INTEGER)
    | TypeIdentifier i -> ty
    | TypeBaseSet s -> TypeBaseSet(super_setName s)
    | TypePFun(ty1,ty2) ->
	TypePowerset(TypeProd(super ty1, super ty2))
    | TypeFun(ty1,ty2) ->
	TypePowerset(TypeProd(super ty1, super ty2))
    | TypeSequence(ty) ->
	TypePowerset(TypeProd(TypeBaseSet(INTEGER), super ty))
    | TypeProd(ty1,ty2) ->
	TypeProd(super ty1, super ty2)
    | TypePowerset(t) -> TypePowerset(super t)
    | Untyped -> ty
and super_setName s =
  match s with
   | NAT
   | NATURAL
   | NAT1
   | NATURAL1
   | INT
   | INTEGER -> INTEGER
   | STRING -> STRING
   | BOOL -> BOOL

(*
let rec type_amn (given_types, type_assocs) = function
  | Machine(head,clauselist) ->
      let (h,type_env_head) =
	type_head (given_types, type_assocs) head
      in
      let (cllist, type_env_new) =
	type_clauselist type_env_head clauselist
      in
	(Machine(h,cllist), type_env_new)
  | Refinement(head,id,clauselist ) ->
      let (h,type_env_head) =
	type_head (given_types, type_assocs) head
      in
      let (cllist, type_env_new) =
	type_clauselist type_env_head clauselist
      in
	(
	  Refinement
	    (h,
	     fst(type_id_module type_env_head id),
	     cllist),
	  type_env_new
	)
  | Implementation(head,id,clauselist) ->
      let (h,type_env_head) =
	type_head (given_types, type_assocs) head
      in
      let (cllist, type_env_new) =
	type_clauselist type_env_head clauselist
      in
	(
	  Implementation
	    (h,
	     fst(type_id_module type_env_head id),
	     cllist),
	  type_env_new
	)
  | EmptyTree ->
      (EmptyTree, type_env)
and
    type_clauselist (given_types, type_assocs) cllist =
  let sorted_clauses=sort_clauses cllist in
    type_alpha_list type_clause (given_types, type_assocs) sorted_clauses
and
    type_head (given_types, type_assocs) =
  function (id,ids) as c  ->
    let (newhead,new_env)=type_dec_id_module (given_types, type_assocs) id in
      ((newhead, ids), snd(type_dec_ids_value new_env ids))
and
    type_deflist (given_types, type_assocs) dlist =
  type_alpha_list type_def (given_types, type_assocs) dlist
and
    type_idexpr (given_types, type_assocs) =
  function (id,expr) ->
    (
      (fst(type_id_value (given_types, type_assocs) id),
       fst(type_expr (given_types, type_assocs) expr)),
      type_env)
and
    type_clause (given_types, type_assocs) = function
      | Constraints(pred) ->
	  (Constraints(fst(type_predicate (given_types, type_assocs) pred)),
	   type_env)
      | Invariant(pred) ->
	  (Invariant(fst(type_predicate (given_types, type_assocs) pred)),
	   type_env)
      | Initialisation(substitution) ->
	  (Initialisation(fst(type_substitution (given_types, type_assocs) substitution)),
	   type_env)
      | Properties(pred) ->
	  (Properties(fst(type_predicate (given_types, type_assocs) pred)),
	   type_env)
      | Values(idexprlist) ->
	  (Values(fst(type_alpha_list type_idexpr (given_types, type_assocs)  idexprlist)),
	   type_env)
      | Assertions(predlist) ->
	  (Assertions(fst(type_alpha_list type_predicate (given_types, type_assocs) predlist)),
	   type_env)
      | Sees(ids) ->
          let (ids_new,type_env_new) =
	    type_dec_ids_module (given_types, type_assocs) ids
          in
	    (Sees(ids_new),type_env_new)
      | Uses(ids) ->
          let (ids_new,type_env_new) =
	    type_dec_ids_module (given_types, type_assocs) ids
          in
	    (Uses(ids_new),type_env_new)
      | Extends(instancelist) ->
	  (Extends(fst(type_alpha_list type_instance (given_types, type_assocs) instancelist)),
	   type_env)
      | Includes(instancelist) ->
          let (instancelist_new,type_env_new) =
	    type_alpha_list type_instance (given_types, type_assocs) instancelist
          in
	    (Includes(instancelist_new),type_env_new)
      | Imports(instancelist) ->
          let (instancelist_new,type_env_new) =
	    type_alpha_list type_instance (given_types, type_assocs) instancelist
          in
	    (Imports(instancelist_new),type_env_new)
      | Promotes(ids) ->
	  (Promotes(fst(type_ids_value (given_types, type_assocs) ids)),type_env)
      | Definitions(deflist) ->
          let (dlist,type_env_new) =
	    type_deflist (given_types, type_assocs) deflist
          in
            (Definitions(dlist),type_env_new)
      | Operations(operationlist) ->
          let (oplist,type_env_new) =
	    type_alpha_list type_operation (given_types, type_assocs) operationlist
          in
	    (Operations(oplist),type_env_new)
      | Sets (setlist) ->
          let (slist,type_env_new) =
	    type_alpha_list type_set (given_types, type_assocs) setlist
          in
	    (Sets(slist),type_env_new)
      | ConstantsConcrete(ids) as cl ->
	  let (newids, newtype)=type_dec_ids_value (given_types, type_assocs) ids in
	    (ConstantsConcrete(newids), newtype)
      | ConstantsAbstract(ids) as cl ->
	  let (newids, newtype)=type_dec_ids_value (given_types, type_assocs) ids in
	    (ConstantsAbstract(newids), newtype)
      | ConstantsHidden(ids) as cl ->
	  let (newids, newtype)=type_dec_ids_value (given_types, type_assocs) ids in
	    (ConstantsHidden(newids), newtype)
      | VariablesConcrete(ids) as cl ->
	  let (newids, newtype)=type_dec_ids_value (given_types, type_assocs) ids in
	    (VariablesConcrete(newids), newtype)
      | VariablesAbstract(ids) as cl ->
	  let (newids, newtype)=type_dec_ids_value (given_types, type_assocs) ids in
	    (VariablesAbstract(newids), newtype)
      | VariablesHidden(ids) as cl ->
	  let (newids, newtype)=type_dec_ids_value (given_types, type_assocs) ids in
	    (VariablesHidden(newids), newtype)
      | Variant(_) -> invalid_arg "typing_new:type_clause:Variant"
and
    type_def (given_types, type_assocs) =
  function Def(id,ids,defBody) ->
    let (_,type_env_new) =
      type_dec_id_value (given_types, type_assocs) id
    in
      (
	Def(id,
	    ids,
	    fst(type_defBody (snd(type_dec_ids_value type_env_new ids)) defBody)
	   ),
	type_env_new
      )
    | FileDef(string) as d ->
	(d,type_env)
and
    type_defBody (given_types, type_assocs) =
  function
    | ExprDefBody(expr) ->
	(ExprDefBody(fst(type_expr (given_types, type_assocs) expr)),type_env)
    | SubstDefBody(substitution) ->
	(SubstDefBody(fst(type_substitution (given_types, type_assocs) substitution)),type_env)
    | PredDefBody(expr) -> raise (Error.Not_implemented("typing_new:type_defBody:PredDefBody"))
and
    type_set (given_types, type_assocs) =
  function
    | SetAbstDec(id) ->
	(SetAbstDec(id),snd(type_dec_id_value (given_types, type_assocs) id))
    | SetEnumDec(id,ids) ->
        let type_env_new =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (
	    SetEnumDec(id,ids),snd(type_dec_id_value type_env_new id)
	  )
and
    type_instance (given_types, type_assocs) =
  function
      (id,exprlist) ->
        let (id_new,type_env_new) =
	  type_dec_id_module (given_types, type_assocs) id
        in
          ((id_new,fst(type_alpha_list type_expr (given_types, type_assocs) exprlist)),
	   type_env_new)
and
    type_type_B (given_types, type_assocs) =
  function
    | TypeNatSetRange(number1,number2) as t ->
        (t,
	 type_env)
    | PredType(expr) ->
        (PredType(fst(type_expr (given_types, type_assocs) expr)),
	 type_env)
    | TypeIdentifier(id) ->
        (TypeIdentifier(fst(type_id_value (given_types, type_assocs) id)),
	 type_env)
    | PFunType(type_B1,type_B3) ->
        (PFunType(fst(type_type_B (given_types, type_assocs) type_B1),
		  fst(type_type_B (given_types, type_assocs) type_B3)),
	 type_env)
    | FunType(type_B1,type_B2) ->
        (FunType(fst(type_type_B (given_types, type_assocs) type_B1),
		 fst(type_type_B (given_types, type_assocs) type_B2)),
	 type_env)
    | ProdType(type_B1,type_B2) ->
        (ProdType(fst(type_type_B (given_types, type_assocs) type_B1),
		  fst(type_type_B (given_types, type_assocs) type_B2)),
	 type_env)
    | Sequence(type_B) ->
        (Sequence(fst(type_type_B (given_types, type_assocs) type_B)),
	 type_env)
    | SubType(type_B,expr) ->
	(SubType(fst(type_type_B (given_types, type_assocs) type_B),
		 fst(type_expr (given_types, type_assocs) expr)),
	 type_env)
    | Fin_B(type_B) ->
        (Fin_B(fst(type_type_B (given_types, type_assocs) type_B)),
	 type_env)
    | Untyped ->
	(Untyped,
	 type_env)
and
    type_field (given_types, type_assocs) =
  function
      (id,type_B) ->
	((fst(type_id_value (given_types, type_assocs) id),fst(type_type_B (given_types, type_assocs) type_B)),
	 type_env)
and
    type_predicate (given_types, type_assocs) =
  function
    | PredParen(pred) ->
        (PredParen(fst(type_predicate (given_types, type_assocs) pred)),
	 type_env)
    | PredNegation(pred) ->
        (PredNegation(fst(type_predicate (given_types, type_assocs) pred)),
	 type_env)
    | PredExists(ids,pred) ->
        (PredExists(ids,fst(type_predicate
			      (snd(type_dec_ids_value (given_types, type_assocs) ids)) pred)),
	 type_env)
    | PredForAll(ids,pred) ->
        (PredForAll(ids,fst(type_predicate
			      (snd(type_dec_ids_value (given_types, type_assocs) ids)) pred)),
	 type_env)
    | PredBin(bop2,pred1,pred2) ->
        (PredBin(bop2,
		 fst(type_predicate (given_types, type_assocs) pred1),
		 fst(type_predicate (given_types, type_assocs) pred2)),
	 type_env)
    | PredAtom(bop2,expr1,expr2) ->
	(PredAtom(bop2,
		  fst(type_expr (given_types, type_assocs) expr1),
		  fst(type_expr (given_types, type_assocs) expr2)),
	 type_env)
    | SubstApply(_) -> invalid_arg "typing_new:type_predicate:SubstApply"
    | PredCall(_) -> raise (Error.Not_implemented("typing_new:type_predicate:PredCall"))
and
    type_operation (given_types, type_assocs) =
  function
      (id,ids1,ids2,substitution) ->
        let type_env_new =
          if !refinement
          then type_env
          else snd(type_dec_id_value (given_types, type_assocs) id)
        in
	let (newids1, typeids1)=type_dec_ids_value type_env_new ids1 in
	let (newids2, typeids2)=type_dec_ids_value typeids1 ids2 in
	  ((fst(type_id_value type_env_new id),
	    newids1,
	    newids2,
	    fst(type_substitution typeids2 substitution)),
           typeids2)
and
    type_expr_sets (given_types, type_assocs) =
  function
    | ExprId(id) ->
        let id_new =
          try
	    fst(type_id_value (given_types, type_assocs) id)
          with Modules.Error(_) ->
	    fst(type_id_type (given_types, type_assocs) id)
        in
          (ExprId(id_new),type_env)
    | expr ->
	type_expr (given_types, type_assocs) expr
and
    type_expr (given_types, type_assocs) =
  function
    | ExprParen(expr) ->
        (ExprParen(fst(type_expr (given_types, type_assocs) expr)),
	 type_env)
    | ExprId(id) ->
	(ExprId(fst(type_id_value (given_types, type_assocs) id)),
	 type_env)
    | ExprFunCall(expr,exprlist) ->
        (ExprFunCall(fst(type_expr (given_types, type_assocs) expr),
		     fst(type_alpha_list type_expr (given_types, type_assocs) exprlist)),
	 type_env)
    | ExprBin(op2,expr1,expr2) ->
        (ExprBin(op2,fst(type_expr (given_types, type_assocs) expr1),
		 fst(type_expr (given_types, type_assocs) expr2)),
	 type_env)
    | ExprUn (op1,expr) ->
        (ExprUn(op1,fst(type_expr (given_types, type_assocs) expr)),
	 type_env)
    | ExprSeq(exprSeq) ->
        (ExprSeq(fst(type_exprSeq (given_types, type_assocs) exprSeq)),
	 type_env)
    | ExprSet(exprSet) ->
        (ExprSet(fst(type_exprSet (given_types, type_assocs) exprSet)),
	 type_env)
    | RelSet(expr1,expr2) ->
        (RelSet(fst(type_expr (given_types, type_assocs) expr1),
		fst(type_expr (given_types, type_assocs) expr2)),
	 type_env)
    | RelSeqComp(expr1,expr2) ->
        (RelSeqComp(fst(type_expr (given_types, type_assocs) expr1),
		    fst(type_expr (given_types, type_assocs) expr2)),
	 type_env)
    | ExprNumber(number) as e ->
	(e,
	 type_env)
    | ExprBoolConstant(bcst) as e ->
	(e,
	 type_env)
    | ExprBool(pred) ->
	let (newpred, newtype)=type_predicate (given_types, type_assocs) pred in
	  (ExprBool(newpred), newtype)
    | ExprString(string) as e  ->
	(e,
	 type_env)
    | ExprNuplet(exprlist) ->
        (ExprNuplet(fst(type_alpha_list type_expr (given_types, type_assocs) exprlist)),
	 type_env)
    | ExprSIGMA(ids,pred1,expr2) ->
        let type_env_sigma =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (ExprSIGMA(ids,
		     fst(type_predicate type_env_sigma pred1),
		     fst(type_expr type_env_sigma expr2)),
	   type_env)
    | ExprPI(ids,pred1,expr2) ->
        let type_env_pi =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (ExprPI(ids,
		  fst(type_predicate type_env_pi pred1),
		  fst(type_expr type_env_pi expr2)),
	   type_env)
    | ExprLambda(ids,pred1,expr2) ->
        let type_env_pi =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (ExprLambda(ids,
		      fst(type_predicate type_env_pi pred1),
		      fst(type_expr type_env_pi expr2)),
	   type_env)
and
    type_exprSeq (given_types, type_assocs) =
  function
    | SeqEnum(exprlist) ->
	(SeqEnum(funmap type_expr (given_types, type_assocs) exprlist),type_env)
    | SeqEmpty ->
	(SeqEmpty,type_env)
and
    type_exprSet (given_types, type_assocs) =
  function
    | SetPredefined(setName) ->
        (SetPredefined(fst(type_setName (given_types, type_assocs) setName)),
	 type_env)
    | SetEnum(exprlist) ->
        (SetEnum(funmap type_expr (given_types, type_assocs) exprlist),
	 type_env)
    | SetCompr(exprlist) ->
        (SetCompr(funmap type_expr (given_types, type_assocs) exprlist),
	 type_env)
    | SetComprPred(ids,pred) ->
        (SetComprPred(ids,
		      fst(type_predicate
			    (snd(type_dec_ids_value (given_types, type_assocs) ids))
			    pred)),
	 type_env)
    | SetEmpty ->
	(SetEmpty,type_env)
    | SetUnionQ(ids,pred1,expr2) ->
        let type_env_temp =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (SetUnionQ(ids,
		     fst(type_predicate type_env_temp pred1),
		     fst(type_expr type_env_temp expr2)),
	   type_env)
    | SetInterQ(ids,pred1,expr2) ->
        let type_env_temp =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (SetInterQ(ids,
		     fst(type_predicate type_env_temp pred1),
		     fst(type_expr type_env_temp expr2)),
	   type_env)
and
    type_exprsubst (given_types, type_assocs) =
  function
      (expr,substitution) ->
	((fst(type_expr (given_types, type_assocs) expr),
	  fst(type_substitution (given_types, type_assocs) substitution)),
	 type_env)
and
    type_predsubst (given_types, type_assocs) =
  function
      (pred,substitution) ->
	((fst(type_predicate (given_types, type_assocs) pred),
	  fst(type_substitution (given_types, type_assocs) substitution)),
	 type_env)
and
    type_substoption (given_types, type_assocs) =
  function
    | None ->
	(None,type_env)
    | Some(subst) ->
        let (s,type_env_new) =
	  type_substitution (given_types, type_assocs) subst
        in
	  (Some(s),
	   type_env_new)
and
    type_exprlistsubst (given_types, type_assocs) =
  function
      (exprlist,substitution) ->
	((fst(type_alpha_list type_expr (given_types, type_assocs) exprlist),
          fst(type_substitution (given_types, type_assocs) substitution)),
	 type_env)

and
    type_substitution (given_types, type_assocs) =
  function
    | SubstOperCall(ids,id,exprlist) ->
        (SubstOperCall(fst(type_ids_value (given_types, type_assocs) ids),
		       fst(type_id_value (given_types, type_assocs) id),
		       funmap type_expr (given_types, type_assocs) exprlist),
	 type_env)
    | SubstBlock(substitution) ->
        (SubstBlock(fst(type_substitution (given_types, type_assocs) substitution)),
	 type_env)
    | SubstPrecondition(pred,substitution) ->
        (SubstPrecondition(fst(type_predicate (given_types, type_assocs) pred),
			   fst(type_substitution (given_types, type_assocs) substitution)),
	 type_env)
    | SubstAssertion(pred,substitution) ->
        (SubstAssertion(fst(type_predicate (given_types, type_assocs) pred),
			fst(type_substitution (given_types, type_assocs) substitution)),
	 type_env)
    | SubstChoice(substitutionlist) ->
        (SubstChoice(funmap type_substitution (given_types, type_assocs) substitutionlist),
	 type_env)
    | SubstIf(predsubstlist,substoption) ->
        (SubstIf(funmap type_predsubst (given_types, type_assocs) predsubstlist,
		 fst(type_substoption (given_types, type_assocs) substoption)),
	 type_env)
    | SubstSelect(predsubstlist,substoption) ->
        (SubstSelect(funmap type_predsubst (given_types, type_assocs) predsubstlist,
		     fst(type_substoption (given_types, type_assocs) substoption)),
	 type_env)
    | SubstCase(expr,exprlistsubstlist,substoption) ->
        (SubstCase(fst(type_expr (given_types, type_assocs) expr),
                   (funmap type_exprlistsubst (given_types, type_assocs) exprlistsubstlist),
                   (fst(type_substoption (given_types, type_assocs) substoption))),
	 type_env)
    | SubstAny(ids,pred,substitution) ->
        let type_env_temp =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (SubstAny(ids,fst(type_predicate type_env_temp pred),
		    fst(type_substitution type_env_temp substitution)),
	   type_env)
    | SubstLet(ids,pred,substitution) ->
        let type_env_temp =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (SubstLet(ids,fst(type_predicate type_env_temp pred),
		    fst(type_substitution type_env_temp substitution)),
	   type_env)
    | SubstVar(ids,substitution) ->
        let type_env_temp =
	  snd(type_dec_ids_value (given_types, type_assocs) ids)
        in
	  (SubstVar(ids,fst(type_substitution type_env_temp substitution)),
	   type_env)
    | SubstWhile(pred1,substitution,expr2,pred3) ->
        (SubstWhile(fst(type_predicate (given_types, type_assocs) pred1),
                    fst(type_substitution (given_types, type_assocs) substitution),
                    fst(type_expr (given_types, type_assocs) expr2),
                    fst(type_predicate (given_types, type_assocs) pred3)),
	 type_env)
    | SubstSkip ->
	(SubstSkip,
	 type_env)
    | SubstSequence(substitution1,substitution2) ->
        (SubstSequence(fst(type_substitution (given_types, type_assocs) substitution1),
		       fst(type_substitution (given_types, type_assocs) substitution2)),
	 type_env)
    | SubstParallel(substitution1,substitution2) ->
        (SubstParallel(fst(type_substitution (given_types, type_assocs) substitution1),
		       fst(type_substitution (given_types, type_assocs) substitution2)),
	 type_env)
    | SubstSetEqualIds(ids,exprlist) ->
        (SubstSetEqualIds(fst(type_ids_value (given_types, type_assocs) ids),
			  funmap type_expr (given_types, type_assocs) exprlist),
	 type_env)
    | SubstSetEqualFun(expr1,exprlist,expr2) ->
        (SubstSetEqualFun(fst(type_expr (given_types, type_assocs) expr1),
			  funmap type_expr (given_types, type_assocs) exprlist,
			  fst(type_expr (given_types, type_assocs) expr2)),
	 type_env)
    | SubstBecomeSuch(ids,pred) ->
        (SubstBecomeSuch(fst(type_ids_value (given_types, type_assocs) ids),
			 fst(type_predicate (given_types, type_assocs) pred)),
	 type_env)
    | SubstSetIn(ids,expr) ->
        (SubstSetIn(fst(type_ids_value (given_types, type_assocs) ids),
		    fst(type_expr (given_types, type_assocs) expr)),
	 type_env)
    | SubstInstanciation(_) -> invalid_arg "typing_new:type_substitution:SubstInstanciation"
*)
