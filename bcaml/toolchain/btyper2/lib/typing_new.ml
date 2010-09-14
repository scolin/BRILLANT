open Blast

module Typing_env =
struct

  type t = (Modules.path * Blast.type_B) list

  let empty = []

  let add tyenv elt = elt::tyenv

  let remove tyenv key = List.remove_assoc key tyenv

  let replace tyenv ((k, _) as elt) =
    let removed_tyenv = remove tyenv k in
      add removed_tyenv elt

  let assoc tyenv key = List.assoc key tyenv

  let mem tyenv key = List.mem_assoc key tyenv

  let mem_typed tyenv key =
    try
      let its_type =
	assoc tyenv key
      in
	match its_type with
	  | Untyped -> false
	  | _ -> true
    with
	Not_found -> false

  let no_untyped tyenv =
    List.filter (fun (_,ty) -> ty <> Untyped) tyenv

end


type typing_env = {
  typed_machine: Blast.amn;
  type_env: Typing_env.t
}

exception TypeMismatch of Modules.path * type_B * type_B
exception TypeEnvMismatch of Modules.path * type_B * type_B
exception TypeMismatchExpr of Blast.expr * type_B * type_B
exception NotSet of type_B
exception NotSetExpr of Blast.expr * type_B
exception NotPowerSet of type_B
exception NotFunType of Blast.expr * type_B
exception NotProduct of type_B
exception NotProductExpr of Blast.expr * type_B
exception NotSequence of type_B
exception NotSequenceExpr of Blast.expr * type_B
exception NotTree of type_B
exception NotTreeExpr of Blast.expr * type_B
exception UntypedId of Blast.id
exception UntypedExpr of Blast.expr
exception ArityError of Blast.expr * Blast.expr
exception RebuildFailure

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
    | LocalOperations(_) -> 11
    | Operations(_) -> 11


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


let rec compare_types ty1 ty2 =
  match ty1, ty2 with
    | TypeNatSetRange(x1,y1), TypeNatSetRange(x2,y2) -> x1 = x2 && y1 = y2
    | TypeIdentifier i1, TypeIdentifier i2 -> i1 = i2
    | TypeBaseSet(s1), TypeBaseSet(s2) -> s1 = s2
    | TypePFun(d1,r1), TypePFun(d2,r2) ->
	(compare_types d1 d2) && (compare_types r1 r2)
    | TypeFun(d1,r1), TypeFun(d2,r2) ->
	(compare_types d1 d2) && (compare_types r1 r2)
    | TypeSequence(r1), TypeSequence(r2)  ->
	(compare_types r1 r2)
    | TypeProd(s1,t1), TypeProd(s2,t2) ->
	(compare_types s1 s2) && (compare_types t1 t2)
    | TypePowerset(t1), TypePowerset(t2) ->
	(compare_types t1 t2)
(* In Untyped cases, we do not know if the types are indeed equal. If
   the algorithm has been correctly applied, Untyped in comparisons
   should not even happen. Hence we say it is false here, contrary to
   the original "btyper" algorithm (typing/tyenv:cmpty1)
*)
    | _,_ -> false


let types_correspond ty1 ty2 =
  compare_types (super ty1) (super ty2)

let check_is_set ty =
  match (super ty) with
    | TypePowerset(_) -> true
    | Untyped -> invalid_arg "check_is_set: Untyped"
    | _ -> false

let inner_type ty =
  match ty with
    | TypePowerset(t) -> t
    | _ -> raise (NotPowerSet(ty))

let get_dom ty =
  match (super ty) with
    | TypePowerset(TypeProd(ty1,_)) -> ty1
    | _ -> raise (NotProduct(ty))

let get_ran ty =
  match (super ty) with
    | TypePowerset(TypeProd(_,ty2)) -> ty2
    | _ -> raise (NotProduct(ty))

let check_is_seq ty =
  match (super ty) with
    | TypePowerset(TypeProd(TypeBaseSet(INTEGER),_)) -> true
    | Untyped -> invalid_arg "check_is_seq: Untyped"
    | _ -> false

let seq_inner_type ty =
  match (super ty) with
    | TypePowerset(TypeProd(TypeBaseSet(INTEGER),t)) -> t
    | _ -> raise (NotSequence(ty))

let build_seq_type ty =
  TypePowerset(TypeProd(TypeBaseSet(INTEGER),ty))

let check_is_tree ty =
  match (super ty) with
    | TypePowerset(TypeProd(
		     TypePowerset(TypeProd(
				    TypeBaseSet(INTEGER),
				    TypeBaseSet(INTEGER)
				  )),
		     _))
      -> true
    | Untyped -> invalid_arg "check_is_tree: Untyped"
    | _ -> false

let tree_inner_type ty =
  match (super ty) with
    | TypePowerset(TypeProd(
		     TypePowerset(TypeProd(
				    TypeBaseSet(INTEGER),
				    TypeBaseSet(INTEGER)
				  )),
		     t))
      -> t
    | _ -> raise (NotTree(ty))

let build_tree_type ty =
  TypePowerset(TypeProd(
		 TypePowerset(TypeProd(
				TypeBaseSet(INTEGER),
				TypeBaseSet(INTEGER)
			      )),
		 ty))


(* FIXME: should be in Id_acc *)
let rec path_of_id = function
  | Id(i) -> i
  | IdTy(i, ty) -> path_of_id i

let path_of_ids = List.map path_of_id

let type_id tyenv = function
  | Id(i) ->
      let found_type =
	try Typing_env.assoc tyenv i
	with Not_found -> raise (UntypedId(Id(i)))
      in
	IdTy(Id(i), found_type)
  | IdTy(i, ty) ->
      let subid = match i with | Id(p) -> p | IdTy(_) -> invalid_arg "type_id:IdTy: doubly typed" in
      let found_type =
	try Typing_env.assoc tyenv subid
	with Not_found -> invalid_arg "type_id:IdTy: should at least appear in tyenv"
      in
	if types_correspond ty found_type then IdTy(i, ty)
	else
	  if found_type = Untyped then IdTy(i, ty)
	  else raise (TypeEnvMismatch(subid, ty, found_type))


let type_ids tyenv ids = List.map (type_id tyenv) ids


let remove_typed_from_untyped_list tyenv pid_list =
  let rec aux_remove_typed_untyped acc left_paths =
    match left_paths with
      | [] -> List.rev acc
      | pid::other_paths ->
	  if Typing_env.mem_typed tyenv pid
	  then aux_remove_typed_untyped acc other_paths
	  else aux_remove_typed_untyped (pid::acc) other_paths
  in
    aux_remove_typed_untyped [] pid_list


let negate_atomic_predicate = function
  | Bbop.Equal -> Bbop.NotEqual
  | Bbop.SubSet -> Bbop.NotSubSet
  | Bbop.StrictSubSet -> Bbop.NotStrictSubSet
  | Bbop.In -> Bbop.NotIn
  | Bbop.NotEqual -> Bbop.Equal
  | Bbop.NotSubSet -> Bbop.SubSet
  | Bbop.NotStrictSubSet -> Bbop.StrictSubSet
  | Bbop.NotIn -> Bbop.In
  | Bbop.Less -> Bbop.GreaterEqual
  | Bbop.LessEqual -> Bbop.Greater
  | Bbop.Greater -> Bbop.LessEqual
  | Bbop.GreaterEqual -> Bbop.Less
  | _ -> invalid_arg "negate_atomic_predicate"



let rec aux_normalize_pred negated = function
  | PredParen(pred) -> PredParen(aux_normalize_pred negated pred)
  | PredNegation(pred) ->
      aux_normalize_pred (not negated) pred
  | PredExists(ids, pred) ->
  (* Can not eliminate negation into a forall, hence above
     negations stop at existential quantification. This is the kind of
     detail that has not been highlighted in the paper. *)
      if negated then PredNegation(PredExists(ids, aux_normalize_pred false pred))
      else PredExists(ids, aux_normalize_pred false pred)
  | PredForAll(ids, pred) ->
      let sub_norm_pred = PredExists(ids, aux_normalize_pred true pred) in
	if negated then sub_norm_pred
	else PredNegation(sub_norm_pred)
  | PredBin(logic_op, pred1, pred2) ->
      begin
	match logic_op with
	  | Bbop.And ->
	      let result_op = if negated then Bbop.Ou else Bbop.And in
		PredBin(result_op,
			aux_normalize_pred negated pred1,
			aux_normalize_pred negated pred2)
	  | Bbop.Implies ->
	      let result_op = if negated then Bbop.And else Bbop.Ou in
		PredBin(result_op,
			aux_normalize_pred (not negated) pred1,
			aux_normalize_pred negated pred2)
	  | Bbop.Ou ->
	      let result_op = if negated then Bbop.And else Bbop.Ou in
		PredBin(result_op,
			aux_normalize_pred negated pred1,
			aux_normalize_pred negated pred2)
	  | Bbop.Equiv ->
	      aux_normalize_pred negated
		(PredBin(Bbop.And,
			 PredBin(Bbop.Implies, pred1, pred2),
			 PredBin(Bbop.Implies, pred2, pred1)))
	  | _ -> invalid_arg ("normalize_pred: malformed predicate")
      end
  | PredAtom(expr_op, expr1, expr2) ->
      let new_expr_op =	if negated then negate_atomic_predicate expr_op else expr_op in
	PredAtom(new_expr_op, expr1, expr2)
  | PredCall(_) ->
      invalid_arg "normalize_pred:PredCall: irrelevant"
  | SubstApply(_) ->
       invalid_arg "normalize_pred:SubstApply: irrelevant"

let normalize_pred = aux_normalize_pred false


(* This confirms that cartesian product is left-associative *)
let rec types_of_prod = function
  | TypeProd(t1, t2) -> (types_of_prod t1)@[t2]
  | t -> [t]

let rec rev_prod_of_types = function
  | [] -> invalid_arg "prod_of_types"
  | [ty] -> ty
  | ty::othertys -> TypeProd(rev_prod_of_types othertys, ty)

(* Building the cartesian product from a list is a bit weird *)
let prod_of_types types_list = rev_prod_of_types (List.rev types_list)


let rec type_ExprBin tyenv binop e1 e2 =
  let (e1', e1type) = type_expr tyenv e1
  and (e2', e2type) = type_expr tyenv e2 in
    match binop with
	(* This is the only place where syntax disambiguation can be done for these operators *)
      | Bbop.Minus ->
	  if types_correspond e1type (TypeBaseSet(Blast.INTEGER))
	  then
	    if types_correspond e1type e2type
	    then (ExprBin(binop, e1', e2'), TypeBaseSet(Blast.INTEGER))
	    else raise (TypeMismatchExpr(e2, e2type, e1type))
	  else
	    if check_is_set e1type then (* It might actually be set difference *)
	      if types_correspond e1type e2type
	      then (ExprBin(Bbop.SetMinus, e1', e2'), e1type)
	      else raise (TypeMismatchExpr(e2, e2type, e1type))
	    else raise (TypeMismatchExpr(e1, e1type, TypeBaseSet(Blast.INTEGER)))
      | Bbop.Mul ->
	  if types_correspond e1type (TypeBaseSet(Blast.INTEGER))
	  then
	    if types_correspond e1type e2type
	    then (ExprBin(binop, e1', e2'), TypeBaseSet(Blast.INTEGER))
	    else raise (TypeMismatchExpr(e2, e2type, e1type))
	  else
	    if check_is_set e1type then (* It might actually be set product *)
	      if check_is_set e2type
	      then (ExprBin(Bbop.CartesianProd, e1', e2'),
		    TypePowerset(TypeProd(inner_type e1type, inner_type e2type)))
	      else raise (TypeMismatchExpr(e2, e2type, e1type))
	    else raise (TypeMismatchExpr(e1, e1type, TypeBaseSet(Blast.INTEGER)))
      | Bbop.Puissance
      | Bbop.Div
      | Bbop.Mod
      | Bbop.Plus ->
	  if types_correspond e1type (TypeBaseSet(Blast.INTEGER))
	  then
	    if types_correspond e2type (TypeBaseSet(Blast.INTEGER))
	    then (ExprBin(binop, e1', e2'), TypeBaseSet(Blast.INTEGER))
	    else raise (TypeMismatchExpr(e2, e2type, TypeBaseSet(Blast.INTEGER)))
	  else raise (TypeMismatchExpr(e1, e1type, TypeBaseSet(Blast.INTEGER)))

(* FIXME: better rename NatSetRange IntSetRange ? *)
      | Bbop.NatSetRange ->
	  if types_correspond e1type (TypeBaseSet(Blast.INTEGER))
	  then
	    if types_correspond e2type (TypeBaseSet(Blast.INTEGER))
	    then (ExprBin(binop, e1', e2'), TypeNatSetRange(e1',e2'))
	    else raise (TypeMismatchExpr(e2, e2type, TypeBaseSet(Blast.INTEGER)))
	  else raise (TypeMismatchExpr(e1, e1type, TypeBaseSet(Blast.INTEGER)))


      | Bbop.CartesianProd ->
	  if check_is_set e1type then
	    if check_is_set e2type
	    then (ExprBin(binop, e1', e2'),
		  TypePowerset(TypeProd(inner_type e1type, inner_type e2type)))
	    else raise (TypeMismatchExpr(e2, e2type, TypePowerset(e2type)))
	  else
	    if types_correspond e1type (TypeBaseSet(Blast.INTEGER))
	    then
	      if types_correspond e1type e2type
		(* This was actually integer multiplication *)
	      then (ExprBin(Bbop.Mul, e1', e2'), TypeBaseSet(Blast.INTEGER))
	      else raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))
	    else raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))

      | Bbop.PartialFunc
      | Bbop.PartialInj
      | Bbop.PartialSurj
      | Bbop.PartialBij ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(ty1), TypePowerset(ty2) ->
		  (ExprBin(binop, e1', e2'),
		   TypePowerset(TypePFun(e1type, e2type)))
	      | TypePowerset(_), _ ->
		  raise (TypeMismatchExpr(e2, e2type, TypePowerset(e2type)))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))
	  end
      | Bbop.TotalFunc
      | Bbop.TotalInj
      | Bbop.TotalSurj
      | Bbop.TotalBij ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(_), TypePowerset(_) ->
		  (ExprBin(binop, e1', e2'),
		   TypePowerset(TypeFun(e1type, e2type)))
	      | TypePowerset(_), _ ->
		  raise (TypeMismatchExpr(e2, e2type, TypePowerset(e2type)))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))
	  end

      | Bbop.OverRideFwd ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(_,_)), TypePowerset(_) ->
		  if types_correspond e1type e2type
		  then (ExprBin(binop, e1', e2'),
			e1type)
		  else raise (TypeMismatchExpr(e2, e2type, e1type))
	      | _, _ ->
		  raise (TypeMismatchExpr(e2, e2type, e1type))
	  end
      | Bbop.OverRideBck ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(_), TypePowerset(TypeProd(_,_)) ->
		  if types_correspond e1type e2type
		  then (ExprBin(binop, e1', e2'),
			e2type)
		  else raise (TypeMismatchExpr(e1, e1type, e2type))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, e2type))
	  end

      | Bbop.AppendSeq ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),elty1)),
		TypePowerset(elty2) ->
		  if types_correspond elty1 elty2
		  then (ExprBin(binop, e1', e2'),
			e1type)
		  else raise (TypeMismatchExpr(e2, e2type, elty1))
	      | TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),elty1)), _ ->
		  raise (TypeMismatchExpr(e2, e2type, elty1))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypeSequence(e1type)))
	  end


      | Bbop.PrependSeq ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(elty1),
		TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),elty2)) ->
		  if types_correspond elty1 elty2
		  then (ExprBin(binop, e1', e2'),
			e2type)
		  else raise (TypeMismatchExpr(e1, e1type, elty2))
	      | _, TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),elty2)) ->
		  raise (TypeMismatchExpr(e1, e1type, elty2))
	      | _, _ ->
		  raise (TypeMismatchExpr(e2, e2type, TypeSequence(e2type)))
	  end

      | Bbop.PrefixSeq
      | Bbop.SuffixSeq ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),_)),
		TypePowerset(TypeBaseSet(Blast.INTEGER)) ->
		  (ExprBin(binop, e1', e2'),
		   e1type)
	      | TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),_)), _ ->
		  raise (TypeMismatchExpr(e2, e2type,TypePowerset(TypeBaseSet(Blast.INTEGER))))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypeSequence(e1type)))
	  end

      | Bbop.ConcatSeq ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),elty1)),
		TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),elty2)) ->
		  if types_correspond elty1 elty2
		  then (ExprBin(binop, e1', e2'),
			e1type)
		  else raise (TypeMismatchExpr(e2, e2type, TypeSequence(elty1)))
	      | TypePowerset(TypeProd(TypeBaseSet(Blast.INTEGER),_)), _ ->
		  raise (TypeMismatchExpr(e2, e2type, e1type))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypeSequence(e1type)))
	  end

      | Bbop.DomRestrict
      | Bbop.DomSubstract ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(ty1), TypePowerset(TypeProd(ty2dom,_)) ->
		  if types_correspond ty1 ty2dom
		  then (ExprBin(binop, e1', e2'),
			e2type)
		  else raise (TypeMismatchExpr(e1, e1type, TypePowerset(ty2dom)))
	      | _, TypePowerset(TypeProd(ty2dom,_)) ->
		  raise (TypeMismatchExpr(e1, e1type, TypePowerset(ty2dom)))
	      | _, _ ->
		  raise (NotProductExpr(e2,e2type))
	  end


      | Bbop.RanRestrict
      | Bbop.RanSubstract ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(_,ty1ran)), TypePowerset(ty2) ->
		  if types_correspond ty1ran ty2
		  then (ExprBin(binop, e1', e2'),
			e1type)
		  else raise (TypeMismatchExpr(e2, e2type, TypePowerset(ty1ran)))
	      | TypePowerset(TypeProd(_,ty1ran)), _ ->
		  raise (TypeMismatchExpr(e2, e2type, TypePowerset(ty1ran)))
	      | _, _ ->
		  raise (NotProductExpr(e1,e1type))
	  end

      | Bbop.InterSets
      | Bbop.UnionSets ->
	  if check_is_set e1type then
	    if types_correspond e1type e2type
(* FIXME: the choice of e1 is purely arbitrary here *)
	    then (ExprBin(binop, e1', e2'), e1type)
	    else raise (TypeMismatchExpr(e2, e2type, e1type))
	  else raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))

      | Bbop.SetMinus ->
	  if check_is_set e1type then
	    if types_correspond e1type e2type
	    then (ExprBin(binop, e1', e2'), e1type)
	    else raise (TypeMismatchExpr(e2, e2type, e1type))
	  else
	    if types_correspond e1type (TypeBaseSet(Blast.INTEGER))
	    then
	      if types_correspond e1type e2type
		(* This was actually integer subtraction *)
	      then (ExprBin(Bbop.Minus, e1', e2'), TypeBaseSet(Blast.INTEGER))
	      else raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))
	    else raise (TypeMismatchExpr(e1, e1type, TypePowerset(e1type)))

      | Bbop.RelProd ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(domty1,ranty1)),
		TypePowerset(TypeProd(domty2,ranty2)) ->
		  if types_correspond domty1 domty2
		  then (ExprBin(binop, e1', e2'),
			TypePowerset(TypeProd(domty1,(TypeProd(ranty1, ranty2)))))
		  else raise (TypeMismatchExpr(e2, e2type, TypePowerset(TypeProd(domty1,ranty2))))
	      | TypePowerset(TypeProd(domty1,_)), _ ->
		  raise (TypeMismatchExpr(e2, e2type, TypePowerset(TypeProd(domty1,e2type))))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypePowerset(TypeProd(e1type, e1type))))
	  end

      | Bbop.ParallelComp ->
	  begin
	    match super e1type, super e2type with
	      | TypePowerset(TypeProd(domty1,ranty1)),
		TypePowerset(TypeProd(domty2,ranty2)) ->
		  (ExprBin(binop, e1', e2'),
		   TypePowerset(TypeProd((TypeProd(domty1, domty2),
					  TypeProd(ranty1, ranty2)))) )
	      | TypePowerset(TypeProd(_,_)), _ ->
		  raise (TypeMismatchExpr(e2, e2type, TypePowerset(TypeProd(e2type, e2type))))
	      | _, _ ->
		  raise (TypeMismatchExpr(e1, e1type, TypePowerset(TypeProd(e1type, e1type))))
	  end

      | Bbop.Image ->
	  begin
	    match super e1type with
	      | TypePowerset(TypeProd(domty1,ranty1)) ->
		  if types_correspond domty1 e2type then
		    (ExprBin(binop, e1', e2'), TypePowerset(ranty1))
		  else raise (TypeMismatchExpr(e2, e2type, TypePowerset(domty1)))
	      | TypePowerset(_) -> raise (NotProduct(e1type))
	  end

      | Bbop.Prj1 ->
	  begin
	    if check_is_set e1type
	    then if check_is_set e2type
	    then (ExprBin(binop, e1', e2'),
		  TypeFun(TypeProd(e1type, e2type), e1type))
	    else raise(NotSetExpr(e2,e2type))
	    else raise(NotSetExpr(e1,e1type))
	  end
      | Bbop.Prj2 ->
	  begin
	    if check_is_set e1type
	    then if check_is_set e2type
	    then (ExprBin(binop, e1', e2'),
		  TypeFun(TypeProd(e1type, e2type), e2type))
	    else raise (NotSetExpr(e2,e2type))
	    else raise (NotSetExpr(e1,e1type))
	  end
(* FIXME: const(elem, seq of trees) seems to be missing *)

      | Bbop.Rank ->
	  if check_is_tree e1type
	  then if check_is_seq e2type
	  then (ExprBin(binop, e1', e2'),
		TypeBaseSet(INTEGER))
	  else raise (NotSequenceExpr(e2, e2type))
	  else raise (NotTreeExpr(e1, e1type))

      | Bbop.Father ->
	  if check_is_tree e1type
	  then if check_is_seq e2type
	  then (ExprBin(binop, e1', e2'),
		TypePowerset(TypeProd(TypeBaseSet(INTEGER),TypeBaseSet(INTEGER))))
	  else raise (NotSequenceExpr(e2, e2type))
	  else raise (NotTreeExpr(e1, e1type))

      | Bbop.SubTree ->
	  if check_is_tree e1type
	  then if check_is_seq e2type
	  then (ExprBin(binop, e1', e2'),
		build_tree_type (tree_inner_type e1type))
	  else raise (NotSequenceExpr(e2, e2type))
	  else raise (NotTreeExpr(e1, e1type))

      | Bbop.Arity ->
	  if check_is_tree e1type
	  then if check_is_seq e2type
	  then (ExprBin(binop, e1', e2'),
		TypeBaseSet(INTEGER))
	  else raise (NotSequenceExpr(e2, e2type))
	  else raise (NotTreeExpr(e1, e1type))

(* let type_expr tyenv expr = (expr, Untyped) *)
and type_expr tyenv = function
  | Blast.ExprParen(e) ->
      let (e', etype) = type_expr tyenv e in
	(ExprParen(e'), etype)

 (* Note: the following code should be changed, would we want to
    annotate all ids, not only those at binding locations *)

  | Blast.ExprId(id) ->
      begin
	match (type_id tyenv id) with
	  | IdTy(_, ty) -> (ExprId(id), ty)
	  | _ -> assert false
      end
  | Blast.ExprFunCall(efun, el) ->
      let (efun', efuntype) = type_expr tyenv efun
      and el', eltypes' = List.split (List.map (type_expr tyenv) el) in
	begin
	  match (super efuntype) with
	    | TypePowerset(TypeProd(ty1, ty2)) ->
		let efun_argtype = prod_of_types eltypes' in
		  if super efun_argtype = ty1
		  then (ExprFunCall(efun',el'), ty2)
		  else raise (TypeMismatchExpr(ExprNuplet(el'), efun_argtype, ty1))
	    | _ -> raise (NotFunType(efun, efuntype))
	end

  | Blast.ExprBin(binop, e1, e2) ->
      type_ExprBin tyenv binop e1 e2
  | _ -> invalid_arg "In being implemented"


(*
  | Blast.ExprUn  of Bbop.op1 * expr
  | Blast.ExprSeq of exprSeq
  | Blast.ExprSet of exprSet
  | Blast.RelSet of expr * expr
  | Blast.RelSeqComp of expr * expr
  | Blast.ExprNumber of number
  | Blast.ExprString of string
  | Blast.ExprNuplet of expr list
  | Blast.ExprSIGMA of id list * predicate * expr
  | Blast.ExprPI of id list * predicate * expr
  | Blast.ExprLambda of id list * predicate * expr
  | Blast.ExprBool of predicate (* bool() *)
   | Blast.ExprBoolConstant of boolConstant
*)

let type_id_in tyenv id set_type =
  let e2_elt_type =
    try inner_type set_type
      (* FIXME: No way to give more information for the error at the moment *)
    with (NotPowerSet(_) as exc) -> raise exc
  in
  let id_path = path_of_id id in
    if Typing_env.mem tyenv id_path then
      try
	match (Typing_env.assoc tyenv id_path) with
	  | Untyped -> Typing_env.replace tyenv (id_path, e2_elt_type)
	  | someType ->
	      (* Looks like it was already typed. Does it match ? *)
	      if types_correspond someType e2_elt_type
	      then tyenv
	      else raise (TypeMismatch(id_path, someType, e2_elt_type))
      with Not_found -> assert false
    else invalid_arg ("type_id_in:" ^ (Id_acc.name_of id) ^ ": untyped not in typing environment")


let type_id_included tyenv id set_type =
  type_id_in tyenv id (TypePowerset(set_type))


let type_id_equal = type_id_included


let type_annotation_in tyenv expr1 expr2 =
  let (expr2', e2type) = type_expr tyenv expr2 in
    match expr1 with
      | ExprId(id) ->
	  (type_id_in tyenv id e2type,
	   expr1,
	   expr2')
      | ExprNuplet(exprs) ->
	  (* expr2 thus has a cartesian product type *)
	  let e2_separate_types = types_of_prod e2type in
	  let rec match_in_types sub_exprs set_types updated_env rev_updated_nuplet =
	    match (sub_exprs, set_types) with
	      | ([], []) -> (updated_env, List.rev rev_updated_nuplet)
	      | ([], _)
	      | (_, []) -> raise (ArityError(expr1, expr2))
	      | (sub_expr::other_exprs, set_type::other_types) ->
		  begin
		  (* Now sub_expr is supposed to be "in" sub_type *)
		  match sub_expr with
		    | ExprId(id) -> (* annotating case, but in a n-uple (does not appear in the ref'ed paper, though *)
			let new_tyenv = type_id_in updated_env id set_type in
			  match_in_types other_exprs other_types new_tyenv (sub_expr::rev_updated_nuplet)
(* FIXME: ExprParen interferes here, invalidating a legitimate type inference *)
		    | not_an_exprid -> (* typechecking case, in a n-uple *)
			let (not_exprid', not_exprid_type) = type_expr tyenv not_an_exprid in
			let inner_set_type =
			  try inner_type set_type
			    (* FIXME: No way to give more information for the error at the moment *)
			  with (NotPowerSet(_) as exc) -> raise exc
			in
			  if types_correspond not_exprid_type inner_set_type
			  then match_in_types other_exprs other_types updated_env (not_exprid'::rev_updated_nuplet)
			  else raise (TypeMismatchExpr(not_an_exprid, not_exprid_type, inner_set_type))
		  end
	  in
	  let (tyenv', nuples) = match_in_types exprs e2_separate_types tyenv [] in
	    (tyenv',
	     ExprNuplet(nuples),
	     expr2')
(* FIXME: ExprParen interferes here, invalidating a legitimate type inference *)
      | _ ->
	  let (expr1', e1type) = type_expr tyenv expr1 in
	  let e2_elt_type =
	    try inner_type e2type
	      (* FIXME: No way to give more information for the error at the moment *)
	    with (NotPowerSet(_) as exc) -> raise exc
	  in
	    if types_correspond e1type e2_elt_type
	    then (tyenv, expr1', expr2')
	    else raise (TypeMismatchExpr(expr1, e1type, e2_elt_type))


let type_annotation_subset tyenv expr1 expr2 =
  let (expr2', e2type) = type_expr tyenv expr2 in
  let () = if not (check_is_set e2type) then invalid_arg "type_annotation_subset: right-hand side not a set" in
    match expr1 with
(* FIXME: ExprParen interferes here, invalidating a legitimate type inference *)
      | ExprId(id) ->
	  (type_id_included tyenv id e2type,
	   expr1,
	   expr2')
      | _ ->
	  let (expr1', e1type) = type_expr tyenv expr1 in
	    if types_correspond e1type e2type
	    then (tyenv, expr1', expr2')
	    else raise (TypeMismatchExpr(expr1, e1type, e2type))

let type_annotation_eq tyenv expr1 expr2 =
  let (expr1', e1type) = type_expr tyenv expr1
  and (expr2', e2type) = type_expr tyenv expr2 in
    match (expr1', expr2') with
      | ExprId(id1), ExprId(id2) ->
	  if e1type = Untyped then
	    if e2type = Untyped then raise (UntypedId(id2))
	    else (type_id_equal tyenv id1 e2type,
		  expr1,
		  expr2)
	  else
	    if e2type = Untyped then
	      (type_id_equal tyenv id2 e1type,
	       expr1,
	       expr2)
	    else
	      if types_correspond e1type e2type
	      then (tyenv, expr1, expr2)
	      else raise (TypeMismatch(path_of_id id1, e1type, e2type))
(* FIXME: ExprParen interferes here, invalidating a legitimate type inference *)
      | ExprId(id1), _ ->
	  if e1type = Untyped then
	    if e2type = Untyped then raise (UntypedExpr(expr2))
	    else (type_id_equal tyenv id1 e2type,
		  expr1,
		  expr2)
	  else
	    if types_correspond e1type e2type
	    then (tyenv, expr1, expr2')
	    else raise (TypeMismatch(path_of_id id1, e1type, e2type))
      | _, ExprId(id2) ->
	  if e2type = Untyped then
	    if e1type = Untyped then raise (UntypedExpr(expr1))
	    else (type_id_equal tyenv id2 e1type,
		  expr1',
		  expr2)
	  else
	    if types_correspond e1type e2type
	    then (tyenv, expr1', expr2)
	    else raise (TypeMismatch(path_of_id id2, e2type, e1type))
      | _, _ ->
	  if types_correspond e1type e2type
	  then (tyenv, expr1', expr2')
	  else raise (TypeMismatchExpr(expr1, e1type, e2type))


let rec type_normalized_pred tyenv = function
  | PredParen(pred) ->
      let (pred', tyenv') = type_normalized_pred tyenv pred in
	(PredParen(pred'), tyenv')

  | PredNegation(pred) ->
      let (pred', tyenv') = type_normalized_pred (Typing_env.no_untyped tyenv) pred in
	(PredNegation(pred'), tyenv')

  | PredExists(ids, pred) ->
      let path_ids = path_of_ids ids in
      let augmented_tyenv = List.fold_left (fun te pi -> Typing_env.add te (pi, Untyped)) tyenv path_ids in
      let (pred', tyenv') = type_normalized_pred augmented_tyenv pred in
(* Now we remove the bindings that will be unseen at upper levels *)
      let typed_ids = type_ids tyenv' ids in
      let tyenv_nobinding =
	List.fold_left
	  (fun te pi -> Typing_env.remove te pi)
	  tyenv'
	  path_ids
      in
	(PredExists(typed_ids, pred'), tyenv_nobinding)

  | PredForAll(ids, pred) -> invalid_arg ("type_normalized_pred:PredForAll: predicate not normalized")

  | PredBin(logic_op, pred1, pred2) ->
      begin
	match logic_op with
	  | Bbop.And ->
	      let (pred1', tyenv') = type_normalized_pred tyenv pred1 in
	      let (pred2', tyenv'') = type_normalized_pred tyenv' pred2 in
		(PredBin(logic_op, pred1', pred2'),
		 tyenv'')
	  | Bbop.Ou ->
	      let (pred1', tyenv') = type_normalized_pred (Typing_env.no_untyped tyenv) pred1 in
	      let (pred2', tyenv'') = type_normalized_pred (Typing_env.no_untyped tyenv) pred2 in
		(PredBin(logic_op, pred1', pred2'),
		 tyenv)
	  | Bbop.Implies | Bbop.Equiv -> invalid_arg ("type_normalized_pred:PredBin: predicate not normalized")
	  | _ -> invalid_arg ("type_normalized_pred: malformed predicate")
      end
  | PredAtom(atom_op, expr1, expr2) ->
(* FIXME: an additional ExprParen most probably breaks things in there *)
      begin
	match atom_op with
	  | Bbop.Less
	  | Bbop.LessEqual
	  | Bbop.Greater
	  | Bbop.GreaterEqual ->
	      (* With these, both expressions should already be typeable *)
	      let (expr1', e1type) = type_expr tyenv expr1
	      and (expr2', e2type) = type_expr tyenv expr2 in
		if (super e1type) = TypeBaseSet(Blast.INTEGER)
		then
		  if (super e2type) = TypeBaseSet(Blast.INTEGER)
		  then (PredAtom(atom_op, expr1', expr2'), tyenv)
		  else raise (TypeMismatchExpr(expr2, e2type, TypeBaseSet(Blast.INTEGER)))
		else raise (TypeMismatchExpr(expr1, e1type, TypeBaseSet(Blast.INTEGER)))

	  | Bbop.Equal ->
	      let (tyenv', expr1', expr2') = type_annotation_eq tyenv expr1 expr2 in
		(PredAtom(atom_op, expr1', expr2'),
		 tyenv')
	  | Bbop.SubSet
	  | Bbop.StrictSubSet ->
	      let (tyenv', expr1', expr2') = type_annotation_subset tyenv expr1 expr2 in
		(PredAtom(atom_op, expr1', expr2'),
		 tyenv')
	  | Bbop.In ->
	      let (tyenv', expr1', expr2') = type_annotation_in tyenv expr1 expr2 in
		(PredAtom(atom_op, expr1', expr2'),
		 tyenv')
(* For the negations, we use the equivalent negated formulation and rebuild
   the original NotSomething once it has been typed *)
	  | Bbop.NotEqual
	  | Bbop.NotSubSet
	  | Bbop.NotStrictSubSet
	  | Bbop.NotIn ->
	      let (pred', tyenv') =
		type_normalized_pred tyenv (PredNegation(PredAtom((negate_atomic_predicate atom_op), expr1, expr2)))
	      in
		begin
		  match pred' with
		    | PredNegation(PredAtom(atom_op', expr1', expr2')) ->
			assert (atom_op' = (negate_atomic_predicate atom_op));
			(PredAtom((atom_op), expr1', expr2'),
			 tyenv')
		    | _ -> raise RebuildFailure
		end
	  | _ -> invalid_arg "type_normalized_pred:PredAtom: malformed predicate"
      end
  | PredCall(_) ->
      invalid_arg "type_normalized_pred:PredCall: irrelevant"
  | SubstApply(_) ->
      invalid_arg "type_normalized_pred:SubstApply: irrelevant"


let rec aux_denormalize_pred negated orig_pred typed_norm_pred =
  match orig_pred, typed_norm_pred with
    | PredParen(opred), PredParen(tnpred) ->
	PredParen(aux_denormalize_pred negated opred tnpred)

    | PredNegation(opred), _ ->
	PredNegation(aux_denormalize_pred (not negated) opred typed_norm_pred)

    | PredExists(ids,opred), PredNegation(PredExists(tids,tnpred)) ->
	if negated then (* OK, things are still consistent *)
	  PredExists(tids, aux_denormalize_pred false opred tnpred)
      else (* something went wrong, this matching is not supposed to be possible *)
	raise RebuildFailure

    | PredExists(ids,opred), PredExists(tids,tnpred) ->
	if negated then raise RebuildFailure
	else PredExists(tids, aux_denormalize_pred false opred tnpred)

    | PredForAll(ids,opred), PredExists(tids,tnpred)  ->
	if negated then
	  PredForAll(tids, aux_denormalize_pred true opred tnpred)
	else raise RebuildFailure

    | PredForAll(ids,opred), PredNegation(PredExists(tids,tnpred)) ->
	if negated then raise RebuildFailure
	else PredForAll(tids, aux_denormalize_pred true opred tnpred)

    | PredBin(ologic_op, opred1, opred2), PredBin(tnlogic_op, tnpred1, tnpred2) ->
	begin
	  match ologic_op with
	    | Bbop.And ->
		if (negated && tnlogic_op = Bbop.Ou)
		  || (not negated && tnlogic_op = Bbop.And)
		then PredBin(ologic_op,
			     aux_denormalize_pred negated opred1 tnpred1,
			     aux_denormalize_pred negated opred2 tnpred2)
		else raise RebuildFailure
	    | Bbop.Ou ->
		if (negated && tnlogic_op = Bbop.And)
		  || (not negated && tnlogic_op = Bbop.Ou)
		then PredBin(ologic_op,
			     aux_denormalize_pred negated opred1 tnpred1,
			     aux_denormalize_pred negated opred2 tnpred2)
		else raise RebuildFailure
	    | Bbop.Implies ->
		if (negated && tnlogic_op = Bbop.And)
		  || (not negated && tnlogic_op = Bbop.Ou)
		then PredBin(ologic_op,
			     aux_denormalize_pred (not negated) opred1 tnpred1,
			     aux_denormalize_pred negated opred2 tnpred2)
		else raise RebuildFailure
	    | Bbop.Equiv ->
		begin
		  match tnlogic_op with
		    | Bbop.And ->
			if negated then raise RebuildFailure
			  (* Equiv can not have been transformed into an "And" if it was negated *)
			else begin
			  match tnpred1, tnpred2 with
			    | PredBin(Bbop.Ou, tnpred11, tnpred12), PredBin(Bbop.Ou, tnpred21, tnpred22) ->
				let found_pred1' = aux_denormalize_pred true opred1 tnpred11
				and found_pred1'' =  aux_denormalize_pred false opred1 tnpred22
				and found_pred2' = aux_denormalize_pred false opred2 tnpred12
				and found_pred2'' = aux_denormalize_pred true opred2 tnpred21 in
				  if found_pred1' = found_pred1'' && found_pred2' = found_pred2''
				  then PredBin(ologic_op, found_pred1', found_pred2')
				  else raise RebuildFailure
			    | _ -> raise RebuildFailure
			end
		    | Bbop.Ou ->
			if negated then begin
			  match tnpred1, tnpred2 with
			    | PredBin(Bbop.And, tnpred11, tnpred12), PredBin(Bbop.And, tnpred21, tnpred22) ->
				let found_pred1' = aux_denormalize_pred false opred1 tnpred11
				and found_pred1'' =  aux_denormalize_pred true opred1 tnpred22
				and found_pred2' = aux_denormalize_pred true opred2 tnpred12
				and found_pred2'' = aux_denormalize_pred false opred2 tnpred21 in
				  if found_pred1' = found_pred1'' && found_pred2' = found_pred2''
				  then PredBin(ologic_op, found_pred1', found_pred2')
				  else raise RebuildFailure
			    | _ -> raise RebuildFailure
			end
			  (* Equiv can not have been transformed into an "Ou" if it was not negated *)
			else raise RebuildFailure
		    | _ -> raise RebuildFailure
		end
	    | _ -> invalid_arg ("aux_denormalize_pred: malformed predicate")
	end
    | PredAtom(oatom_op, oexpr1, oexpr2), PredAtom(tnatom_op, tnexpr1, tnexpr2) ->
	if (negated && tnatom_op = negate_atomic_predicate oatom_op )
	  || (not negated && tnatom_op = oatom_op)
	then PredAtom(oatom_op, tnexpr1, tnexpr2)
	else raise RebuildFailure
    | PredCall(_), _ ->
	invalid_arg "aux_denormalize_pred:PredCall: irrelevant"
    | SubstApply(_), _ ->
	invalid_arg "aux_denormalize_pred:SubstApply: irrelevant"
    | _, _ -> raise RebuildFailure


(*
  The (pos,neg) parameter corresponds to the env_ty
  pairing in the original btyper algorithm. Bbop.In a nutshell,
  we try to emulate ForAll and Implies elimination as required
  by Bodeveix and Filali's typechecking algorithm. To that end, one
  separates positively expressed untyped ids and negatively expressed.
  Only positively expressed ids should be typeable. This is what was
  done in the "original" btyper.
*)
let rec type_pred tyenv (pos,neg) = function
  | PredParen(pred) ->
      let (pred', tyenv') = type_pred tyenv (pos,neg) pred in
	(PredParen(pred'), tyenv')

  | PredNegation(pred) ->
      let (pred', tyenv') = type_pred tyenv (neg,pos) pred in
	(PredNegation(pred'), tyenv')

  | PredExists(ids, pred) ->
      let path_ids = path_of_ids ids in
      let (pred', tyenv') = type_pred tyenv (path_ids@pos, neg) pred in
(* Now we remove the bindings that will be unseen at upper levels *)
      let typed_ids = type_ids tyenv' ids in
      let tyenv_nobinding =
	List.fold_left
	  (fun te pi -> Typing_env.remove te pi)
	  tyenv'
	  path_ids
      in
	(PredExists(typed_ids, pred'), tyenv_nobinding)

  | PredForAll(ids, pred) ->
      let path_ids = path_of_ids ids in
      let (pred', tyenv') = type_pred tyenv (pos,path_ids@neg) pred in
      let typed_ids = type_ids tyenv' ids in
      let tyenv_nobinding =
	List.fold_left
	  (fun te pi -> Typing_env.remove te pi)
	  tyenv'
	  path_ids
      in
	(PredForAll(typed_ids, pred'), tyenv_nobinding)

  | PredBin(logic_op, pred1, pred2) ->
(* FIXME: I do not like the idea of Bbop.SubSet being possible for a PredBin *)
      let (pred1', tyenv') =
	match logic_op with
	  | Bbop.And -> type_pred tyenv (pos,[]) pred1
	  | Bbop.Implies -> type_pred tyenv (neg, [])  pred1
(* TODO: check that Equiv behaves as expected here *)
	  | Bbop.Ou | Bbop.Equiv -> type_pred tyenv ([],[]) pred1
	  | _ -> invalid_arg ("type_pred: malformed predicate")
      in
      let pos' = remove_typed_from_untyped_list tyenv' pos in
      let (pred2', tyenv'') =
	match logic_op with
	  | Bbop.And -> type_pred tyenv' (pos',[]) pred2
	  | Bbop.Implies -> type_pred tyenv' (pos',[]) pred2
	  | Bbop.Ou | Bbop.Equiv -> type_pred tyenv' ([],[]) pred2
	  | _ -> invalid_arg ("type_pred:PredBin: malformed predicate")
      in
	(PredBin(logic_op, pred1', pred2'),
	 tyenv'')

  | PredAtom(atom_op, expr1, expr2) ->
(* FIXME: an additional ExprParen most probably breaks things in there *)
      begin
	match atom_op with
	  | Bbop.Less
	  | Bbop.LessEqual
	  | Bbop.Greater
	  | Bbop.GreaterEqual ->
	      (* With these, both expressions should already be typeable *)
	      let (expr1', e1type) = type_expr tyenv expr1
	      and (expr2', e2type) = type_expr tyenv expr2 in
		if (super e1type) = TypeBaseSet(Blast.INTEGER)
		then
		  if (super e2type) = TypeBaseSet(Blast.INTEGER)
		  then (PredAtom(atom_op, expr1', expr2'), tyenv)
		  else raise (TypeMismatchExpr(expr2, e2type, TypeBaseSet(Blast.INTEGER)))
		else raise (TypeMismatchExpr(expr1, e1type, TypeBaseSet(Blast.INTEGER)))

	  | Bbop.Equal ->
	      let (tyenv', expr1', expr2') = type_annotation_eq tyenv expr1 expr2 in
		(PredAtom(atom_op, expr1', expr2'),
		 tyenv')
	  | Bbop.SubSet
	  | Bbop.StrictSubSet ->
	      let (tyenv', expr1', expr2') = type_annotation_subset tyenv expr1 expr2 in
		(PredAtom(atom_op, expr1', expr2'),
		 tyenv')
	  | Bbop.In ->
	      let (tyenv', expr1', expr2') = type_annotation_in tyenv expr1 expr2 in
		(PredAtom(atom_op, expr1', expr2'),
		 tyenv')
(* For the negations, we use the equivalent negated formulation and rebuild the original NotSomething once it has been typed *)
	  | Bbop.NotEqual
	  | Bbop.NotSubSet
	  | Bbop.NotStrictSubSet
	  | Bbop.NotIn ->
	      begin
		let (pred', tyenv') =
		  type_pred tyenv (pos,neg)
		    (PredNegation(PredAtom((negate_atomic_predicate atom_op), expr1, expr2)))
		in
		  match pred' with
		    | PredNegation(PredAtom(atom_op', expr1', expr2')) ->
			assert (atom_op' = (negate_atomic_predicate atom_op));
			(PredAtom(atom_op, expr1', expr2'),
			 tyenv')
		    | _ -> raise RebuildFailure
	      end
	  | _ -> invalid_arg "type_pred:PredAtom: malformed predicate"
      end
  | PredCall(_) ->
      invalid_arg "type_pred:PredCall: irrelevant"
  | SubstApply(_) ->
       invalid_arg "type_pred:SubstApply: irrelevant"

