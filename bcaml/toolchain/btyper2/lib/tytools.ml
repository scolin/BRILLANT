open Blast

(* The various exceptions for warning of a typechecking error *)

exception TypeMismatch of Modules.path * type_B * type_B
exception TypeEnvMismatch of Modules.path * type_B * type_B
exception TypeMismatchExpr of Blast.expr * type_B * type_B
exception NotSet of type_B
exception NotSetExpr of Blast.expr * type_B
exception NotPowerSet of type_B
exception NotFunType of Blast.expr * type_B
exception NotRelation of type_B
exception NotProduct of type_B
exception NotProductExpr of Blast.expr * type_B
exception NotSequence of type_B
exception NotSequenceExpr of Blast.expr * type_B
exception NotTree of type_B
exception NotTreeExpr of Blast.expr * type_B
exception PartiallyUntyped
exception UntypedId of Blast.id
exception UntypedExpr of Blast.expr
exception ArityError of Blast.expr * Blast.expr



  (* [super ty] calculates the maximal type of the passed type
     construct. It corresponds to the \uparrow operator of the
     Bodeveix-Filali paper *)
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


(* [compare_types ty1 ty2] tells if [ty1] and [ty2] are the same
   type. In the context of a typechecking algorithm, it should be
   combined with [super] *)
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
	  (* This exception is then used for performing type unification *)
    | Untyped ,_
    | _, Untyped -> raise PartiallyUntyped
    | _ -> false

(* See the commentary of [compare_types] above *)
let types_correspond ty1 ty2 =
  compare_types (super ty1) (super ty2)

(* Here follows many small but useful functions, for making the
   algorithms more readable *)

let check_is_set ty =
  match ty with
    | TypePFun(_)
    | TypeFun(_)
    | TypeSequence(_)
    | TypePowerset(_) -> true
    | Untyped -> raise PartiallyUntyped
    | _ -> false

let inner_type ty =
  match ty with
    | TypePFun(t1,t2) -> TypeProd(t1,t2)
    | TypeFun(t1,t2) -> TypeProd(t1,t2)
    | TypeSequence(t) -> TypeProd(TypeBaseSet(Blast.INTEGER), t)
    | TypePowerset(t) -> t
    | Untyped -> raise PartiallyUntyped
    | _ -> raise (NotPowerSet(ty))

let get_dom ty =
  match ty with
    | TypePFun(t1,t2) -> t1
    | TypeFun(t1,t2) -> t1
    | TypeSequence(t) -> TypeBaseSet(Blast.INTEGER)
    | TypePowerset(TypeProd(t1,_)) -> t1
    | Untyped -> raise PartiallyUntyped
    | _ -> raise (NotRelation(ty))

let get_ran ty =
  match ty with
    | TypePFun(t1,t2) -> t2
    | TypeFun(t1,t2) -> t2
    | TypeSequence(t) -> t
    | TypePowerset(TypeProd(_,t2)) -> t2
    | Untyped -> raise PartiallyUntyped
    | _ -> raise (NotRelation(ty))

let is_integer_subset ty =
  match ty with
    | TypeNatSetRange(_)
    | TypeBaseSet(NAT)
    | TypeBaseSet(NATURAL)
    | TypeBaseSet(NAT1)
    | TypeBaseSet(NATURAL1)
    | TypeBaseSet(INT)
    | TypeBaseSet(INTEGER) -> true
    | _ -> false

(* All the expressions corresponding to the following subtypes might
   be used as sequences. This distinction is a bit useless for
   checking ("super ty" could be used) but for the extraction function
   it avoids losing too much precise type information. *)
let check_is_seq ty =
  match ty with
    | TypeSequence(t) -> true
    | TypePFun(t,_) when is_integer_subset t -> true
    | TypeFun(t,_) when is_integer_subset t -> true
    | TypePowerset(TypeProd(t,_)) when is_integer_subset t -> true
    | Untyped -> raise PartiallyUntyped
    | _ -> false

let seq_inner_type ty =
  match ty with
    | TypeSequence(t) -> t
    | TypePFun(t1,t2) when is_integer_subset t1 -> t2
    | TypeFun(t1,t2) when is_integer_subset t1 -> t2
    | TypePowerset(TypeProd(t1,t2)) when is_integer_subset t1 -> t2
    | Untyped -> raise PartiallyUntyped
    | _ -> raise (NotSequence(ty))

let build_super_seq_type ty =
  TypePowerset(TypeProd(TypeBaseSet(INTEGER),ty))

let build_seq_type ty=
  TypeSequence(ty)

let check_is_tree ty =
  match (super ty) with
    | TypePowerset(TypeProd(
		     TypePowerset(TypeProd(
				    TypeBaseSet(INTEGER),
				    TypeBaseSet(INTEGER)
				  )),
		     _))
      -> true
    | Untyped -> raise PartiallyUntyped
    | _ -> false

let has_tree_path_type ty =
  match (super ty) with
    | TypePowerset(TypeProd(TypeBaseSet(INTEGER), TypeBaseSet(INTEGER) )) ->
	true
    | TypePowerset(TypeProd(TypeBaseSet(INTEGER), Untyped ))
    | TypePowerset(TypeProd(Untyped, TypeBaseSet(INTEGER) ))
    | TypePowerset(TypeProd(Untyped, Untyped))
    | TypePowerset(Untyped)
    | Untyped -> raise PartiallyUntyped
    | _ -> false


let tree_inner_type ty =
  match ty with
    | TypePFun(t1,t2) when has_tree_path_type t1 -> t2
    | TypeFun(t1,t2) when has_tree_path_type t1 -> t2
    | TypePowerset(TypeProd(t1,t2)) when has_tree_path_type t1 -> t2
    | Untyped -> raise PartiallyUntyped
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

(* Gives a way of comparing two unique identifiers *)
(* FIXME: should be in Id_acc *)
let rec compare_paths p1 p2 =
  match p1, p2 with
    | Modules.Pident(i1), Modules.Pident(i2) ->
	Pervasives.compare (Modules.Ident.number i1) (Modules.Ident.number i2)
    | Modules.Pdot(sp1, s1), Modules.Pdot(sp2, s2) ->
	let subpath_comp = compare_paths sp1 sp2 in
	if  subpath_comp = 0 then Pervasives.compare s1 s2
	else subpath_comp
    | Modules.Pident(_), Modules.Pdot(_) -> -1
    | Modules.Pdot(_), Modules.Pident(_) -> 1


module Typing_env =
struct
  (* FIXME: this structure could be optimized later on by some form of
     association set, for instance. This should speed up type
     associations lookahead. The use of a hash table is discouraged
     because of in-place modifications. At the moment we use a sorted
     list, for simplicity, no double entry and some speed. *)

  type t = (Modules.path * Blast.type_B) list

  let empty = []

  let unsafe_add tyenv elt = elt::tyenv

  let rec add tyenv (key, ty) =
    match tyenv with
      | [] -> []
      | (x,t)::tyenv' ->
	  if compare_paths key x < 0 then (x,t)::(add tyenv' (key, ty))
	  else if compare_paths key x > 0 then (key,ty)::tyenv
	  else if types_correspond ty t then tyenv
	  else raise(TypeEnvMismatch(key, ty, t))

  (* Removes the entry with the provided key. As the list is sorted,
     the function stops as soon as possible *)
  let rec remove tyenv key =
    match tyenv with
      | [] -> []
      | (x,t)::tyenv' ->
	  if compare_paths key x < 0 then (x,t)::(remove tyenv' key)
	  else if compare_paths key x > 0 then tyenv
	  else tyenv

  let rec replace tyenv (key, ty) =
    match tyenv with
      | [] -> raise Not_found
      | (x,t)::tyenv' ->
	  if compare_paths key x < 0 then (x,t)::(add tyenv' (key, ty))
	  else if compare_paths key x > 0 then tyenv
	  else (key, ty)::tyenv'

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

let type_id tyenv = function
  | Id(i) ->
      let found_type =
	try Typing_env.assoc tyenv i
	with Not_found -> raise (UntypedId(Id(i)))
      in
	IdTy(Id(i), found_type)
  | IdTy(i, ty) ->
      let subpath =
	match i with
	  | Id(p) -> p
	  | IdTy(_) -> invalid_arg "type_id:IdTy: doubly typed"
      in
      let found_type =
	try Typing_env.assoc tyenv subpath
	with Not_found ->
(* FIXME: insert the name of the id in the error message *)
	  invalid_arg "type_id:IdTy: should at least appear in tyenv"
      in
	if types_correspond ty found_type then IdTy(i, ty)
	else
	  if found_type = Untyped then IdTy(i, ty)
	  else raise (TypeEnvMismatch(subpath, ty, found_type))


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

(* Tells if the type structure is not totally specified. It might be
   useful because of the polymorphism of the empty set, that makes one
   build a structure with an untyped part *)
let rec has_untyped_part ty =
  match ty with
    | TypeNatSetRange _ -> false
    | TypeIdentifier i -> false
    | TypeBaseSet s -> false
    | TypePFun(ty1,ty2) ->
	(has_untyped_part ty1) or (has_untyped_part ty2)
    | TypeFun(ty1,ty2) ->
	(has_untyped_part ty1) or (has_untyped_part ty2)
    | TypeSequence(ty1) -> has_untyped_part ty1
    | TypeProd(ty1,ty2) ->
	(has_untyped_part ty1) or (has_untyped_part ty2)
    | TypePowerset(ty1) -> has_untyped_part ty1
    | Untyped -> true


