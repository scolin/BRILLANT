(* $Id$ *)

(*\section{Global process}*)
(*Cette section présente les fonctions d'interfaces, qui vont chercher les bonnes fonctions de création de PO *)

(*i*)
(* Variables that will change the nature of the generated proof obligations *)

(*Ces variables dépendent des options de création des PO lors de l'invocation du bgop*)

(*Cette option est là pour générer des PO sans les developper*)
let atelierB_generation = ref false 
(*Cette option est là pour générer des PO au plus prés du modéle de l'atelier B*)
let bbook_generation = ref false 
(*Cette option est là pour activer le mode Expression Depourvue de Sens*)
let eds_generation = ref false 

let set_atelierB_generation () = atelierB_generation:=true


let set_bbook_generation () = bbook_generation:=true


let set_eds_generation () = eds_generation := true

(*i*)

(*Applique la fonction po_gen, qui crée des PO, au projet, applique les post-traitements adaptés aux options et affiche la description du type de PO généré.*)
let po_generate description po_gen project mchid output_directory=
  try
    begin
      let _ = Error.debug description in
      let _ = Error.debug ("Treated machine:" ^ (Id_acc.name_of mchid)) in
      let auxpos=po_gen project mchid in
      let calculatedpos=
	
	(*Début du post-traitement des PO...*)
	if (not !bbook_generation) 
	then 
	  let expanded_pos=List.map (Gop_lib.expand_po project mchid) auxpos in
	  List.map Gop_lib.calculate expanded_pos
	else auxpos in
      let explodedpos=
	if !atelierB_generation 
	then List.flatten (List.map Gop_lib.explode calculatedpos)
	else calculatedpos in

        List.iter 
	  (Gop_lib.display_or_save output_directory (not !bbook_generation)) 
	  explodedpos
    end
  with
    | Po_adt.No_po -> 
	Gop_lib.no_po description
    | Error.Not_implemented msg -> 
	Error.not_implemented (description ^ ":" ^ msg)
    | Invalid_argument e -> Gop_lib.po_cant_generate (description ^ ":" ^ e)
    | Error.Error msg -> Error.error ("po_generate:" ^ description ^ ":" ^ msg)
    | err -> (Error.warning description; raise err)

(*
  une liste de couples où sont à droite toute les étapes de créations de PO (à partir des fonctions de gop_mch.ml) et à gauche une description de tout cela.
*)
let machine_pos=[
  (Gop_mch.initialization, 
   "[3.1] Checking Initialization" );
  (Gop_mch.assertions, 
   "[3.2] Checking Assertions" );
  (Gop_mch.operations, 
   "[3.3] Checking Operations" );
  (Gop_mch.includes_invariant, 
   "[?.?] Checking Initialisation for Included Components" );
  (Gop_mch.includes_params, 
   "[?.?] Checking Parameters for Included Components" );
  (Gop_mch.includes_assertions, 
   "[?.?] Checking Assertions of Included Components" );
  (Gop_mch.includes_operations, 
   "[?.?] Checking Operations of Included Components" );
  (Gop_mch.uses_invariant, 
   "[?.?] Checking Initialisations of Used Components" );
  (Gop_mch.uses_operations,
   "[?.?] Checking Operations of Used Components");
  (Gop_mch.uses_assertions, 
   "[?.?] Checking Assertions of Used Components")]

(*Idem avec les fonctions de créations de PO liées aux raffinements*)
let refinement_pos=[
  (Gop_ref.params, "[4.1] Checking Parameters refinement");
  (Gop_ref.assertions, "[4.2] Checking Assertion refinement");
  (Gop_ref.invariant, "[4.3] Checking Initialization refinement");
  (Gop_ref.operations, "[4.4] Checking Operations refinement")]

(*Idem avec les fonctions de créations de PO liées aux implémentations*)
let implementation_pos=[
  (Gop_imp.params, 
   "[] Checking Parameters of Implementation");
  (Gop_imp.values, 
   "[5.2] Checking Valuations of Implementation");
  (Gop_imp.assertions, 
   "[5.3] Checking Assertions of Implementation");
  (Gop_imp.initialization, 
   "[5.4] Checking Initialization of Implementation");
  (Gop_imp.operations, 
   "[??] Checking Operations of Implementation")]

(*Idem avec les fonctions de créations de PO liées aux EDS*)
let eds_pos=[
  (Beds.eds_generate_properties, "Checking non-sens properties");
  (Beds.eds_generate_initialization, "Checking non-sens Initialization");
  (Beds.eds_generate_invariant, "Checking non-sens invariant");
  (Beds.eds_generate_assertion, "Checking non-sens assertion");
  (Beds.eds_generate_precondition, "Checking non-sens precondition of operation");
  (Beds.eds_generate_operations, "Checking non-sens operation")]

(*Crée les PO liées à gop_mch en utilisant la liste machine_pos pour donenr la bonne fonction de génération à po_generate*)
let gop_machine project mchid output_directory=
  let _ = Error.debug ("Entering gop_machine") in
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("gop_machine:" ^ msg)
      | err -> (Error.warning "gop_machine : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split machine_pos in
    List.iter2 generate descriptions mchfuns

(*idem avec les PO de raffinement*)
let gop_refinement project mchid output_directory=
  let _ = Error.debug ("Entering gop_refinement") in
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("gop_refinement:" ^ msg)
      | err -> (Error.warning "gop_refinement : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split refinement_pos in
    List.iter2 generate descriptions mchfuns

(*idem avec les PO d'implementation*)
let gop_implementation project mchid output_directory=
  let _ = Error.debug ("Entering gop_implementation") in
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("gop_implementation:" ^ msg)
      | err -> (Error.warning "gop_implementation : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split implementation_pos in
    List.iter2 generate descriptions mchfuns


(*idem avec les PO d'EDS*)
let gop_EDS project mchid output_directory=
  let _ = Error.debug ("Entering beds") in
  let generate description genfunction=
    try
      po_generate description genfunction project mchid output_directory
    with
      | Error.Error msg -> Error.debug ("beds: " ^ msg)
      | err -> (Error.warning "Beds : unexpected error"; raise err)
  in
  let (mchfuns, descriptions)=List.split eds_pos in
    List.iter2 generate descriptions mchfuns


