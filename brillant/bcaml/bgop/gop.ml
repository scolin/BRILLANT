(* $Id$ *)

(*\section{Global process}*)


(*i*)
(* Variables that will change the nature of the generated proof obligations *)

let atelierB_generation = ref false 
let bbook_generation = ref false 
let eds_generation = ref false 

let set_atelierB_generation () = atelierB_generation:=true


let set_bbook_generation () = bbook_generation:=true


let set_eds_generation () = eds_generation := true

(*i*)


let po_generate description po_gen project mchid output_directory=
  try
    begin
      let _=Error.debug description in
      let _=Error.debug ("Treated machine:" ^ (Id_acc.name_of mchid)) in
      let auxpos=po_gen project mchid in
      let calculatedpos=
	if (not !bbook_generation) 
	then let expanded_pos=List.map (Gop_lib.expand_po project mchid) auxpos in
	  List.map Gop_lib.calculate expanded_pos
	else auxpos in
      let explodedpos=
	if !atelierB_generation then List.flatten (List.map Gop_lib.explode calculatedpos)
	else calculatedpos in

        List.iter (Gop_lib.display_or_save output_directory (not !bbook_generation)) explodedpos
    end
  with
    | Po_adt.No_po -> Gop_lib.no_po description
    | Error.Not_implemented msg -> Error.not_implemented (description ^ ":" ^ msg)
    | Invalid_argument e -> Gop_lib.po_cant_generate (description ^ ":" ^ e)
    | Error.Error msg -> Error.error ("po_generate:" ^ description ^ ":" ^ msg)
    | err -> (Error.warning description; raise err)


let machine_pos=[
  (Gop_mch.po_Initialization, 
   "[3.1] Checking Initialization" );
  (Gop_mch.po_Assertions, 
   "[3.2] Checking Assertions" );
  (Gop_mch.po_Operations, 
   "[3.3] Checking Operations" );
  (Gop_mch.po_Includes_invariant, 
   "[?.?] Checking Initialisation for Included Components" );
  (Gop_mch.po_Includes_params, 
   "[?.?] Checking Parameters for Included Components" );
  (Gop_mch.po_Includes_assertions, 
   "[?.?] Checking Assertions of Included Components" );
  (Gop_mch.po_Includes_operations, 
   "[?.?] Checking Operations of Included Components" );
  (Gop_mch.po_Uses_invariant, 
   "[?.?] Checking Initialisations of Used Components" );
  (Gop_mch.po_Uses_operations,
   "[?.?] Checking Operations of Used Components");
  (Gop_mch.po_Uses_assertions, 
   "[?.?] Checking Assertions of Used Components")]


let refinement_pos=[
  (Gop_ref.po_Refines_params, "[4.1] Checking Parameters refinement");
  (Gop_ref.po_Refines_assertions, "[4.2] Checking Assertion refinement");
  (Gop_ref.po_Refines_invariant, "[4.3] Checking Initialization refinement");
  (Gop_ref.po_Refines_operations, "[4.4] Checking Operations refinement")]


let implementation_pos=[
  (Gop_imp.po_Implements_params, 
   "[] Checking Parameters of Implementation");
  (Gop_imp.po_Implements_values, 
   "[5.2] Checking Valuations of Implementation");
  (Gop_imp.po_Implements_assertions, 
   "[5.3] Checking Assertions of Implementation");
  (Gop_imp.po_Implements_initialization, 
   "[5.4] Checking Initialization of Implementation");
  (Gop_imp.po_Implements_operations, 
   "[??] Checking Operations of Implementation")]



let gop_machine project mchid output_directory=
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("gop_machine:" ^ msg)
      | err -> (Error.warning "gop_machine : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split machine_pos in
    List.iter2 generate descriptions mchfuns

let gop_refinement project mchid output_directory=
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("gop_refinement:" ^ msg)
      | err -> (Error.warning "gop_refinement : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split refinement_pos in
    List.iter2 generate descriptions mchfuns

let gop_implementation project mchid output_directory=
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("gop_implementation:" ^ msg)
      | err -> (Error.warning "gop_implementation : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split implementation_pos in
    List.iter2 generate descriptions mchfuns



