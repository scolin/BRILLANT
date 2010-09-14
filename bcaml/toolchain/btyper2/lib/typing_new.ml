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


let typed_env env =
  List.filter (fun (i,t) -> t <> Untyped) env

let corresponding_types ty1 ty2 =
  ty1 = ty2

let  type_id tyenv id = function
  | Id(i) ->
      let found_type =
	try List.assoc i tyenv
	with Not_found -> raise (UntypedId(id))
      in
	IdTy(id, found_type)
  | IdTy(i, ty) ->
      let subid = match i with | Id(p) -> p | IdTy(_) -> invalid_arg "type_id:IdTy: doubly typed" in
      let found_type =
	try List.assoc subid tyenv
	with Not_found -> invalid_arg "type_id:IdTy: should at least appear in tyenv"
      in
	if corresponding_types ty found_type then id
	else
	  if found_type = Untyped then id
	  else raise (TypeError(found_type, ty))


(*
let rec type_pred tyenv = function
  | PredParen(pred) ->
      (PredParen(type_pred tyenv pred),
       tyenv)
  | PredNegation(pred) ->
      let typed_tyenv = typed_env tyenv in
      let (typed_pred, sub_tyenv) = type_pred typed_tyenv pred in
	(PredNegation(typed_pred),
	 tyenv)
  | PredExists(ids, pred) ->
      let new_tyenv = List.fold_left (fun i l -> (i, Untyped)::l) tyenv ids in
      let (typed_pred, sub_tyenv) = type_pred new_tyenv pred in
	PredExists(

 of id list * predicate
  | PredForAll of id list * predicate
  | PredBin of Bbop.bop2 * predicate * predicate
  | PredAtom of Bbop.bop2 * expr * expr
  | PredCall(_) ->
      invalid_arg "type_pred:PredCall: irrelevant"
  | SubstApply(_) ->
       invalid_arg "type_pred:SubstApply: irrelevant"



let rec type_expr tyenv = function
  | ExprParen(expr) ->
      ExprParen(type_expr expr)
  | ExprId(i) ->
      ExprId(type_id tyenv i)
  | ExprFunCall(expr, args) ->
      let typed_calling = type_expr tyenv expr in
      let typed_args = List.map (type_expr tyenv) args in
	ExprFunCall(typed_calling, typed_args)
  | ExprBin(binop, expr1, expr2) ->
      ExprBin(binop, type_expr tyenv expr1, type_expr tyenv expr2)
  | ExprUn(unnop, expr1) ->
      ExprUn(unop, type_expr tyenv expr1)
  | ExprUn  of Bbop.op1 * expr
  | ExprSeq of exprSeq
  | ExprSet of exprSet
  | RelSet of expr * expr
  | RelSeqComp of expr * expr
  | ExprNumber of number
  | ExprString of string
  | ExprNuplet of expr list
  | ExprSIGMA of id list * predicate * expr
  | ExprPI of id list * predicate * expr
  | ExprLambda of id list * predicate * expr
  | ExprBool of predicate (* bool() *)
  | ExprBoolConstant of boolConstant


*)
