(* $Id$ *)

open Blast


open Except


let org2prefix = function
    Local -> []
  | Remote l -> List.filter (fun x -> x <> "") (List.map fst l)
  | OrgRefine (r,l) -> List.filter (fun x -> x <> "") (List.map fst l)
  | Prefix l -> l

let add_org p m = function
    Local -> Remote [p,m]
  | Remote l -> Remote ((p,m)::l)
  | OrgRefine _ -> raise (NotYetImplemented "Tyenv.add_org (OrgRefine)")
  | Prefix l -> raise (NotYetImplemented "Tyenv.add_org (Prefix)")

let name_of_Id = function Id(_,s,_,_) -> s

let prefix_of_Id = function Id(p,_,_,_) -> org2prefix p

let id2ty = function Id (_,_,Some t,_) -> t | _ -> Untyped


let remote_amn_org mid =
  let p = prefix_of_Id mid and m = name_of_Id mid in
  if p = [] then Remote ["",m] else Remote [List.hd p,m]

let refine_amn_org mid = OrgRefine (name_of_Id mid,[])

let set2id = function
    SetAbstDec i -> i
  | SetEnumDec (i,_) -> i
  | SetRecordsDec (i,_) -> i



let as_Cst (Id(p,n,t,_)) = Id(p,n,t,Bbop.Cst)

let as_StateVar (Id(p,n,t,_)) = Id(p,n,t,Bbop.StateVar)

let as_LocVar (Id(p,n,t,_)) = Id(p,n,t,Bbop.LocVar)

let as_Set (Id(p,n,t,_)) = Id(p,n,t,Bbop.Set)

let as_OpName (Id(p,n,t,_)) = Id(p,n,t,Bbop.OpName)

let as_MachineName (Id(p,n,t,_)) = Id(p,n,t,Bbop.MachineName)
