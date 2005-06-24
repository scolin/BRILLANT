val output_directory : string ref
val include_directories : string list ref
val add_include_dir : string -> unit
val basic_path : unit -> unit
val dest_set : string -> unit
val ab_like : unit -> unit
val bbook_set : unit -> unit
val eds_set : unit -> unit
val filenames : string list ref
val projectnames : string list ref
val add_filename : string -> unit
val add_projectname : string -> unit
val args : (Arg.key * Arg.spec * Arg.doc) list
val treat_machine : Project.project -> Blast.id -> 'a -> unit
val process_file : string -> unit
val process_project : string -> unit
val process_filenames : unit -> unit
val process_projectnames : unit -> unit
val do_generate : unit -> unit
