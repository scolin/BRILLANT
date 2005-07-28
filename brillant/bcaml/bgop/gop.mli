(* $Id$ *)

(**Here are the interface function that call PO-generating function and post-proceeding function depending on options
@author Samuel Colin*)

(** Variables that will change the nature of the generated proof obligations 
@author Samuel Colin*)

(** Generate PO as close as possible as AtelierB would
@author Samuel Colin*)
val atelierB_generation : bool ref

(** Do not expand PO
@author Samuel Colin*)
val bbook_generation : bool ref

(** Activate the Meaningless Expression Handling
@author Samuel Colin*)
val eds_generation : bool ref

(**Initialize the atelierB_generation
@author Samuel Colin*)
val set_atelierB_generation : unit -> unit

(**Initialize the BBook_generation
@author Samuel Colin*)
val set_bbook_generation : unit -> unit

(**Initialize the EDS_generation
@author Samuel Colin*)
val set_eds_generation : unit -> unit

(**Apply the PO-generating function po_gen to the given machine, then post-proceed the POs depending on the options (see above) and finally write it
@author Samuel Colin
@param description  description of the PO-generating function
@param po_gen the function that generate the POs
@param project the active project
@param mchid the machine that is to be worked on
@param output_directory the directory where PO should be written*)
val po_generate :
  string ->
  (Project.t -> Blast.id -> Po_adt.t list) ->
  Project.t -> Blast.id -> string -> unit

(**list of PO-generating function related to machine along with the description of the function
@author Samuel Colin*)
val machine_pos :
  ((Project.t -> Blast.id -> Po_adt.t list) * string) list

(**list of PO-generating function related to refinement along with the description of the function
@author Samuel Colin*)
val refinement_pos :
  ((Project.t -> Blast.id -> Po_adt.t list) * string) list

(**list of PO-generating function related to implementation along with the description of the function
@author Samuel Colin*)
val implementation_pos :
  ((Project.t -> Blast.id -> Po_adt.t list) * string) list

(**Create PO related with machine by using po_generate with the PO-generating function stored in machine_pos
@author Samuel Colin
@param project the active project
@param mchid the machine that is to be worked on
@param output_directory the directory where PO should be written*)
val gop_machine : Project.t -> Blast.id -> string -> unit

(**Create PO related with refinement by using po_generate with the PO-generating function stored in machine_pos
@author Samuel Colin
@param project the active project
@param mchid the machine that is to be worked on
@param output_directory the directory where PO should be written*)
val gop_refinement : Project.t -> Blast.id -> string -> unit

(**Create PO related with implementation by using po_generate with the PO-generating function stored in machine_pos
@author Samuel Colin
@param project the active project
@param mchid the machine that is to be worked on
@param output_directory the directory where PO should be written*)
val gop_implementation : Project.t -> Blast.id -> string -> unit

(**Create PO related with non-sens expression by using po_generate with the PO-generating function stored in machine_pos
@author Tisserant Pierre
@param project the active project
@param mchid the machine that is to be worked on
@param output_directory the directory where PO should be written*)
val gop_EDS : Project.t -> Blast.id -> string -> unit
