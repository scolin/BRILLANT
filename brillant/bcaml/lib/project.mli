(* $Id *)

type machine_context = { machine : Blast.amn; context : Modules.Scope.t; }

type machine_assoc = Blast.id * machine_context

module OrderedMachineAssoc :
  sig type t = machine_assoc val compare : 'a * 'b -> 'a * 'c -> int end

module MachineSet :
  sig
    type elt = OrderedMachineAssoc.t
    type t = Set.Make(OrderedMachineAssoc).t
    val empty : t
    val is_empty : t -> bool
    val mem : elt -> t -> bool
    val add : elt -> t -> t
    val singleton : elt -> t
    val remove : elt -> t -> t
    val union : t -> t -> t
    val inter : t -> t -> t
    val diff : t -> t -> t
    val compare : t -> t -> int
    val equal : t -> t -> bool
    val subset : t -> t -> bool
    val iter : (elt -> unit) -> t -> unit
    val fold : (elt -> 'a -> 'a) -> t -> 'a -> 'a
    val for_all : (elt -> bool) -> t -> bool
    val exists : (elt -> bool) -> t -> bool
    val filter : (elt -> bool) -> t -> t
    val partition : (elt -> bool) -> t -> t * t
    val cardinal : t -> int
    val elements : t -> elt list
    val min_elt : t -> elt
    val max_elt : t -> elt
    val choose : t -> elt
    val split : elt -> t -> t * bool * t
  end

type project = { graph : Blast.id Bgraph.t; machines : MachineSet.t; }

val get_project_id : project -> Blast.id
val project_to_string : project -> string
val find : project -> Blast.id -> MachineSet.elt
val subproject : project -> Blast.id -> project
val buildProject_aux :
  (string, project) Hashtbl.t ->
  project ->
  Blast.amn list ->
  (string * Bgraph.linkType * string) list -> string -> project

val buildProject : Blast.amn list -> project

val get_root_machine : project -> MachineSet.elt
val find_name : project -> string -> MachineSet.elt

val machines_ids : project -> Blast.id list

(*MG
val emptyProject : project

val mem_name : project -> string -> bool
val mem : project -> Blast.id -> bool




val add :
  project ->
  Blast.id Bgraph.edge list -> MachineSet.elt list -> project
val merge : project -> project -> project
val replace : project -> Blast.id -> project -> project

val all_subprojects : project -> Bgraph.linkType -> Blast.id -> project list
val get_context : project -> Modules.Scope.t
val getMoreAbstractId : project -> Blast.id -> Blast.id
val getMoreConcreteId : project -> Blast.id -> Blast.id
val get_ops_names : Blast.amn -> string list
val find_machine_with_opname : Blast.amn list -> string -> string list
val find_machine : string -> Blast.amn list -> Blast.amn
val addRenamesLinks :
  (string * Bgraph.linkType * string) list ->
  (string * Bgraph.linkType * string) list
val build_dependencies :
  Blast.amn -> Blast.amn list -> (string * Bgraph.linkType * string) list
val prefix_source :
  string -> Modules.Scope.t -> Blast.id * 'a * 'b -> Blast.id * 'a * 'b
val prefix_edge :
  string ->
  Modules.Scope.t -> Blast.id * 'a * Blast.id -> Blast.id * 'a * Blast.id
val getRenamed : project -> Blast.id -> MachineSet.elt
val prefixProject :
  (string, project) Hashtbl.t ->
  project ->
  project -> Modules.Scope.t -> string -> Id_handling.Idset.elt -> project
val findMachine : Blast.amn list -> string -> Blast.amn
val transform_edge :
  Blast.id list -> string * 'a * string -> Blast.id * 'a * Blast.id

val projectRepository : (string, project) Hashtbl.t


*)
