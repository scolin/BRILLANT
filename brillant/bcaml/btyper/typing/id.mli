(* $Id *)

(** Module spécifique de gestion des identificateurs *)


val org2prefix : Blast.origine -> string list

val add_org : string -> string -> Blast.origine -> Blast.origine

val name_of_Id : Blast.id -> string
val prefix_of_Id : Blast.id -> string list
val id2ty : Blast.id -> Blast.type_B

val remote_amn_org : Blast.id -> Blast.origine
val refine_amn_org : Blast.id -> Blast.origine


val set2id : Blast.set -> Blast.id


val as_Cst : Blast.id -> Blast.id
val as_StateVar : Blast.id -> Blast.id
val as_LocVar : Blast.id -> Blast.id
val as_Set : Blast.id -> Blast.id
val as_OpName : Blast.id -> Blast.id
val as_MachineName : Blast.id -> Blast.id

