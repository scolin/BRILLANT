(* $Id$ *)

open Definitions

(* Miscellaneous functions related to parsing *)

(* open Amn_cache *)

let string_of_lexeme lexeme =
  match lexeme with
    | Bparser.EOF -> "EOF"
    | Bparser.B_NUMBER(s) -> "B_NUMBER:" ^ s
    | Bparser.B_STRING(s) -> "B_STRING:" ^ s
    | Bparser.B_IDENTIFIER(s) -> "B_IDENTIFIER: " ^ s
    | Bparser.B_MACHINE(s) -> "B_MACHINE: " ^ s
    | Bparser.B_CONSTRAINTS(s) -> "B_CONSTRAINTS: " ^ s
    | Bparser.B_SEES(s) -> "B_SEES: " ^ s
    | Bparser.B_SETS(s) -> "B_SETS: " ^ s
    | Bparser.B_CONSTANTS(s) -> "B_CONSTANTS: " ^ s
    | Bparser.B_CONCRETE_CONSTANTS(s) -> "B_CONCRETE_CONSTANTS: " ^ s
    | Bparser.B_ABSTRACT_CONSTANTS(s) -> "B_ABSTRACT_CONSTANTS: " ^ s
    | Bparser.B_VISIBLE_CONSTANTS(s) -> "B_VISIBLE_CONSTANTS: " ^ s
    | Bparser.B_HIDDEN_CONSTANTS(s) -> "B_HIDDEN_CONSTANTS: " ^ s
    | Bparser.B_PROPERTIES(s) -> "B_PROPERTIES: " ^ s
    | Bparser.B_INCLUDES(s) -> "B_INCLUDES: " ^ s
    | Bparser.B_PROMOTES(s) -> "B_PROMOTES: " ^ s
    | Bparser.B_EXTENDS(s) -> "B_EXTENDS: " ^ s
    | Bparser.B_USES(s) -> "B_USES: " ^ s
    | Bparser.B_VARIABLES(s) -> "B_VARIABLES: " ^ s
    | Bparser.B_CONCRETE_VARIABLES(s) -> "B_CONCRETE_VARIABLES: " ^ s
    | Bparser.B_ABSTRACT_VARIABLES(s) -> "B_ABSTRACT_VARIABLES: " ^ s
    | Bparser.B_VISIBLE_VARIABLES(s) -> "B_VISIBLE_VARIABLES: " ^ s
    | Bparser.B_HIDDEN_VARIABLES(s) -> "B_HIDDEN_VARIABLES: " ^ s
    | Bparser.B_INVARIANT(s) -> "B_INVARIANT: " ^ s
    | Bparser.B_INITIALISATION(s) -> "B_INITIALISATION: " ^ s
    | Bparser.B_LOCAL_OPERATIONS(s) -> "B_LOCAL_OPERATIONS: " ^ s
    | Bparser.B_OPERATIONS(s) -> "B_OPERATIONS: " ^ s
    | Bparser.B_REFINEMENT(s) -> "B_REFINEMENT: " ^ s
    | Bparser.B_REFINES(s) -> "B_REFINES: " ^ s
    | Bparser.B_IMPLEMENTATION(s) -> "B_IMPLEMENTATION: " ^ s
    | Bparser.B_IMPORTS(s) -> "B_IMPORTS: " ^ s
    | Bparser.B_DEFINITIONS(s) -> "B_DEFINITIONS: " ^ s
    | Bparser.B_VALUES(s) -> "B_VALUES: " ^ s
    | Bparser.B_ASSERTIONS(s) -> "B_ASSERTIONS: " ^ s
    | Bparser.B_or(s) -> "B_or: " ^ s
    | Bparser.B_setminus(s) -> "B_setminus: " ^ s
    | Bparser.B_not(s) -> "B_not: " ^ s
    | Bparser.B_SKIP(s) -> "B_SKIP: " ^ s
    | Bparser.B_BEGIN(s) -> "B_BEGIN: " ^ s
    | Bparser.B_PRE(s) -> "B_PRE: " ^ s
    | Bparser.B_IF(s) -> "B_IF: " ^ s
    | Bparser.B_THEN(s) -> "B_THEN: " ^ s
    | Bparser.B_ELSIF(s) -> "B_ELSIF: " ^ s
    | Bparser.B_ELSE(s) -> "B_ELSE: " ^ s
    | Bparser.B_ASSERT(s) -> "B_ASSERT: " ^ s
    | Bparser.B_ANY(s) -> "B_ANY: " ^ s
    | Bparser.B_WHERE(s) -> "B_WHERE: " ^ s
    | Bparser.B_LET(s) -> "B_LET: " ^ s
    | Bparser.B_BE(s) -> "B_BE: " ^ s
    | Bparser.B_IN(s) -> "B_IN: " ^ s
    | Bparser.B_CHOICE(s) -> "B_CHOICE: " ^ s
    | Bparser.B_OR(s) -> "B_OR: " ^ s
    | Bparser.B_SELECT(s) -> "B_SELECT: " ^ s
    | Bparser.B_WHEN(s) -> "B_WHEN: " ^ s
    | Bparser.B_CASE(s) -> "B_CASE: " ^ s
    | Bparser.B_OF(s) -> "B_OF: " ^ s
    | Bparser.B_EITHER(s) -> "B_EITHER: " ^ s
    | Bparser.B_VAR(s) -> "B_VAR: " ^ s
    | Bparser.B_WHILE(s) -> "B_WHILE: " ^ s
    | Bparser.B_DO(s) -> "B_DO: " ^ s
    | Bparser.B_VARIANT(s) -> "B_VARIANT: " ^ s
    | Bparser.B_NAT(s) -> "B_NAT: " ^ s
    | Bparser.B_NATONE(s) -> "B_NATONE: " ^ s
    | Bparser.B_NATURAL(s) -> "B_NATURAL: " ^ s
    | Bparser.B_NATURALONE(s) -> "B_NATURALONE: " ^ s
    | Bparser.B_INT(s) -> "B_INT: " ^ s
    | Bparser.B_INTEGER(s) -> "B_INTEGER: " ^ s
    | Bparser.B_false(s) -> "B_false: " ^ s
    | Bparser.B_true(s) -> "B_true: " ^ s
    | Bparser.B_POW(s) -> "B_POW: " ^ s
    | Bparser.B_FIN(s) -> "B_FIN: " ^ s
    | Bparser.B_POWONE(s) -> "B_POWONE: " ^ s
    | Bparser.B_FINONE(s) -> "B_FINONE: " ^ s
    | Bparser.B_union(s) -> "B_union: " ^ s
    | Bparser.B_inter(s) -> "B_inter: " ^ s
    | Bparser.B_UNION(s) -> "B_UNION: " ^ s
    | Bparser.B_INTER(s) -> "B_INTER: " ^ s
    | Bparser.B_id(s) -> "B_id: " ^ s
    | Bparser.B_dom(s) -> "B_dom: " ^ s
    | Bparser.B_cod(s) -> "B_cod: " ^ s
    | Bparser.B_ran(s) -> "B_ran: " ^ s
    | Bparser.B_iterate(s) -> "B_iterate: " ^ s
    | Bparser.B_closure(s) -> "B_closure: " ^ s
    | Bparser.B_closureone(s) -> "B_closureone: " ^ s
    | Bparser.B_card(s) -> "B_card: " ^ s
    | Bparser.B_max(s) -> "B_max: " ^ s
    | Bparser.B_min(s) -> "B_min: " ^ s
    | Bparser.B_mod(s) -> "B_mod: " ^ s
    | Bparser.B_SIGMA(s) -> "B_SIGMA: " ^ s
    | Bparser.B_PI(s) -> "B_PI: " ^ s
    | Bparser.B_seq(s) -> "B_seq: " ^ s
    | Bparser.B_iseq(s) -> "B_iseq: " ^ s
    | Bparser.B_seqone(s) -> "B_seqone: " ^ s
    | Bparser.B_iseqone(s) -> "B_iseqone: " ^ s
    | Bparser.B_perm(s) -> "B_perm: " ^ s
    | Bparser.B_conc(s) -> "B_conc: " ^ s
    | Bparser.B_front(s) -> "B_front: " ^ s
    | Bparser.B_tail(s) -> "B_tail: " ^ s
    | Bparser.B_first(s) -> "B_first: " ^ s
    | Bparser.B_last(s) -> "B_last: " ^ s
    | Bparser.B_size(s) -> "B_size: " ^ s
    | Bparser.B_rev(s) -> "B_rev: " ^ s
    | Bparser.B_bool(s) -> "B_bool: " ^ s
    | Bparser.B_END(s) -> "B_END: " ^ s
    | Bparser.B_minus(s) -> "B_minus: " ^ s
    | Bparser.B_tilde(s) -> "B_tilde: " ^ s
    | Bparser.B_plus(s) -> "B_plus: " ^ s
    | Bparser.B_power(s) -> "B_power: " ^ s
    | Bparser.B_concatseq(s) -> "B_concatseq: " ^ s
    | Bparser.B_mul(s) -> "B_mul: " ^ s
    | Bparser.B_div(s) -> "B_div: " ^ s
    | Bparser.B_equal(s) -> "B_equal: " ^ s
    | Bparser.B_conjonction(s) -> "B_conjonction: " ^ s
    | Bparser.B_less(s) -> "B_less: " ^ s
    | Bparser.B_greater(s) -> "B_greater: " ^ s
    | Bparser.B_comma(s) -> "B_comma: " ^ s
    | Bparser.B_semicolon(s) -> "B_semicolon: " ^ s
    | Bparser.B_in(s) -> "B_in: " ^ s
    | Bparser.B_setin(s) -> "B_setin: " ^ s
    | Bparser.B_equivalence(s) -> "B_equivalence: " ^ s
    | Bparser.B_subset(s) -> "B_subset: " ^ s
    | Bparser.B_notsubset(s) -> "B_notsubset: " ^ s
    | Bparser.B_implies(s) -> "B_implies: " ^ s
    | Bparser.B_strictsubset(s) -> "B_strictsubset: " ^ s
    | Bparser.B_notstrictsubset(s) -> "B_notstrictsubset: " ^ s
    | Bparser.B_notin(s) -> "B_notin: " ^ s
    | Bparser.B_notequal(s) -> "B_notequal: " ^ s
    | Bparser.B_lessorequal(s) -> "B_lessorequal: " ^ s
    | Bparser.B_greaterorequal(s) -> "B_greaterorequal: " ^ s
    | Bparser.B_relation(s) -> "B_relation: " ^ s
    | Bparser.B_rel(s) -> "B_rel: " ^ s
    | Bparser.B_fnc(s) -> "B_fnc: " ^ s
    | Bparser.B_cartesianprod(s) -> "B_cartesianprod: " ^ s
    | Bparser.B_totalfunc(s) -> "B_totalfunc: " ^ s
    | Bparser.B_partialfunc(s) -> "B_partialfunc: " ^ s
    | Bparser.B_totalsurject(s) -> "B_totalsurject: " ^ s
    | Bparser.B_partialsurject(s) -> "B_partialsurject: " ^ s
    | Bparser.B_totalinject(s) -> "B_totalinject: " ^ s
    | Bparser.B_partialinject(s) -> "B_partialinject: " ^ s
    | Bparser.B_partialbij(s) -> "B_partialbij: " ^ s
    | Bparser.B_bijection(s) -> "B_bijection: " ^ s
    | Bparser.B_operationsig(s) -> "B_operationsig: " ^ s
    | Bparser.B_simplesubst(s) -> "B_simplesubst: " ^ s
    | Bparser.B_CURLYOPEN(s) -> "B_CURLYOPEN: " ^ s
    | Bparser.B_CURLYCLOSE(s) -> "B_CURLYCLOSE: " ^ s
    | Bparser.B_PARENOPEN(s) -> "B_PARENOPEN: " ^ s
    | Bparser.B_PARENCLOSE(s) -> "B_PARENCLOSE: " ^ s
    | Bparser.B_BRACKOPEN(s) -> "B_BRACKOPEN: " ^ s
    | Bparser.B_BRACKCLOSE(s) -> "B_BRACKCLOSE: " ^ s
    | Bparser.B_parallelcomp(s) -> "B_parallelcomp: " ^ s
    | Bparser.B_mapletorpair(s) -> "B_mapletorpair: " ^ s
    | Bparser.B_domainrestrict(s) -> "B_domainrestrict: " ^ s
    | Bparser.B_rangerestrict(s) -> "B_rangerestrict: " ^ s
    | Bparser.B_domainsubstract(s) -> "B_domainsubstract: " ^ s
    | Bparser.B_rangesubstract(s) -> "B_rangesubstract: " ^ s
    | Bparser.B_overrideforward(s) -> "B_overrideforward: " ^ s
    | Bparser.B_overridebackward(s) -> "B_overridebackward: " ^ s
    | Bparser.B_relprod(s) -> "B_relprod: " ^ s
    | Bparser.B_prependseq(s) -> "B_prependseq: " ^ s
    | Bparser.B_appendseq(s) -> "B_appendseq: " ^ s
    | Bparser.B_prefixseq(s) -> "B_prefixseq: " ^ s
    | Bparser.B_suffixseq(s) -> "B_suffixseq: " ^ s
    | Bparser.B_natsetrange(s) -> "B_natsetrange: " ^ s
    | Bparser.B_unionsets(s) -> "B_unionsets: " ^ s
    | Bparser.B_intersectionsets(s) -> "B_intersectionsets: " ^ s
    | Bparser.B_lambda(s) -> "B_lambda: " ^ s
    | Bparser.B_emptyset(s) -> "B_emptyset: " ^ s
    | Bparser.B_seqempty(s) -> "B_seqempty: " ^ s
    | Bparser.B_point(s) -> "B_point: " ^ s
    | Bparser.B_such(s) -> "B_such: " ^ s
    | Bparser.B_forall(s) -> "B_forall: " ^ s
    | Bparser.B_exists(s) -> "B_exists: " ^ s
    | Bparser.B_double_equal(s) -> "B_double_equal: " ^ s
    | Bparser.B_MAXINT(s) -> "B_MAXINT: " ^ s
    | Bparser.B_MININT(s) -> "B_MININT: " ^ s
    | Bparser.B_prjone(s) -> "B_prjone: " ^ s
    | Bparser.B_prjtwo(s) -> "B_prjtwo: " ^ s
    | Bparser.B_succ(s) -> "B_succ: " ^ s
    | Bparser.B_pred(s) -> "B_pred: " ^ s
    | Bparser.B_tree(s) -> "B_tree: " ^ s
    | Bparser.B_btree(s) -> "B_btree: " ^ s
    | Bparser.B_top(s) -> "B_top: " ^ s
    | Bparser.B_sons(s) -> "B_sons: " ^ s
    | Bparser.B_prefix(s) -> "B_prefix: " ^ s
    | Bparser.B_postfix(s) -> "B_postfix: " ^ s
    | Bparser.B_sizet(s) -> "B_sizet: " ^ s
    | Bparser.B_mirror(s) -> "B_mirror: " ^ s
    | Bparser.B_rank(s) -> "B_rank: " ^ s
    | Bparser.B_father(s) -> "B_father: " ^ s
    | Bparser.B_subtree(s) -> "B_subtree: " ^ s
    | Bparser.B_arity(s) -> "B_arity: " ^ s
    | Bparser.B_left(s) -> "B_left: " ^ s
    | Bparser.B_right(s) -> "B_right: " ^ s
    | Bparser.B_infix(s) -> "B_infix: " ^ s
    | Bparser.B_BOOL(s) -> "B_BOOL: " ^ s

let string_of_lexemes lexemes =
  String.concat "\n"
    (List.map string_of_lexeme lexemes)

let lexemize lexbuf =
  let rec aux_parse acc =
    let new_token = Blexer.token lexbuf in
    if new_token = Bparser.EOF
      (* TODO: Maybe not the best place for definition expansion *)
    then Definitions.expanse (List.rev acc)
    else aux_parse (new_token::acc)
  in
  try
    let expanded = aux_parse [] in
    let () = print_endline "Expanded lexemes" in
    let () = print_endline (string_of_lexemes expanded) in
    expanded
  with
      MalformedDefinition(s, l) -> begin
	print_endline s;
	print_endline (string_of_lexemes l);
	raise (MalformedDefinition(s, l))
      end


let lexemize_chan chan = lexemize (Lexing.from_channel chan)

let lexemize_string str = lexemize (Lexing.from_string str)

let build_dummy_lexer lexemes =
  let dummy_lexbuf = Lexing.from_string "" in
  let my_lexemes = ref lexemes in
  let next_token (dummy_lexbuf: Lexing.lexbuf) =
    match !my_lexemes with
      | [] -> Bparser.EOF
      | s::t ->
	begin
	  my_lexemes := t;
	  s
	end
  in
  (next_token, dummy_lexbuf)

let parse_channel chan=
  let lexemes = lexemize_chan chan in
  let (next_token, dummy_lexbuf) = build_dummy_lexer lexemes in
  Bparser.amn next_token dummy_lexbuf

let parse_string str=
  let lexemes = lexemize_string str in
  let (next_token, dummy_lexbuf) = build_dummy_lexer lexemes in
  Bparser.amn next_token dummy_lexbuf


let retrieve_ast_from filename =
  (* Error.debug ("Retrieving : " ^ filename);
     if Hashtbl.mem repository filename *)
  if Amn_cache.already_in filename
  then 
    let _= Error.debug ("Found already parsed " ^ filename) in
      Amn_cache.find filename
  else
    try  
      let here = "retrieve_ast_from" in
      let cin = 
	try
	  if Bfile.isBfile filename
	  then open_in filename
	  else invalid_arg (here ^": Not a B file : " ^ filename)
	with 
	    Not_found -> invalid_arg (here ^": file not found : " ^ filename)
	  | err -> raise err
      in 
	(* Parsing of the found file *)
	begin
	  try
	    Error.debug ("Parsing of "^ filename);
	    let res=parse_channel cin in
	      close_in cin; 
	      Amn_cache.add filename res;
	      (*MG	      Hashtbl.add repository filename res; *)
	      res
	  with 
	      Blast.Parse_error(nb,errmsg) -> 
		let 
		    (string_error,line,col) = Linenum.for_position filename nb  in
		  close_in cin;
		  Error.parsing_failure filename line col errmsg;
		  invalid_arg (here ^ ": parse error :" ^ errmsg)
	    | err-> close_in cin; 
		raise err
	end
    with 
      | Sys_error s ->  
	  ( Error.warning ("retrieve_ast_from : "^s); 
	    raise (Sys_error s) )
      | err -> 
	  ( Error.warning "retrieve_ast_from : error"; 
	    raise err )
	  
	  
	  
(*
  let machineStock = Hashtbl.create 50
  
  
  let retrieve_machines dirs filename=
  
  let stock=ref [] in
  let newdirs=(Filename.dirname filename)::dirs in
  let newmchname=Filename.chop_extension (Filename.basename filename) in
  
  let rec aux_retrieve_machines dirs mchname=
  if List.mem_assoc mchname !stock
  then ()
  else
  let topmachine=
  if Hashtbl.mem machineStock mchname 
  then Hashtbl.find machineStock mchname 
  else 
  begin
  let retrmch=retrieve_ast_from (Bfile.find_filename dirs mchname) in
  Hashtbl.add machineStock mchname retrmch;
  retrmch
  end
  in
  
  let includedids=Blast_acc.get_included_mchids topmachine in
  let usedids=Blast_acc.get_used_mchids topmachine in
  let seenids=Blast_acc.get_seen_mchids topmachine in
  let importedids=Blast_acc.get_imported_mchids topmachine in
  let extendedids=Blast_acc.get_extended_mchids topmachine in
      let refinedid=
  if Blast_acc.is_abstract_machine topmachine then None 
  else Some(Blast_acc.get_refined_name topmachine)
  in
  
  let modsnames=List.map
  Id_acc.name_without_prefix
  (includedids@usedids@seenids@importedids@extendedids)
  in
  let allnames=
  match refinedid with
  | None -> modsnames
  | Some(refid) -> (Id_acc.name_without_prefix refid)::modsnames
  in
  begin
  stock:=(mchname, topmachine)::!stock;
  List.iter (aux_retrieve_machines dirs) allnames
  end
  in
  begin
  aux_retrieve_machines newdirs newmchname;
  snd (List.split !stock)
  end
*)
	  
	  
let retrieve_all_machines dir=
  let allFiles=Bfile.listOfDirectory dir in
  let fullPathFiles=
    List.map (fun s -> dir ^ "/" ^ s) 
      allFiles in
  let goodFiles=
    List.filter 
      Bfile.isBfile 
      fullPathFiles in
    List.map retrieve_ast_from goodFiles
      
      
let getNeededNames machine=
  let includedids=Blast_acc.get_included_mchids machine in
  let usedids=Blast_acc.get_used_mchids machine in
  let seenids=Blast_acc.get_seen_mchids machine in
  let importedids=Blast_acc.get_imported_mchids machine in
  let extendedids=Blast_acc.get_extended_mchids machine in
  let refinedid=
    if Blast_acc.is_abstract_machine machine then None 
    else Some(Blast_acc.get_refined_name machine)
  in
    
  let modsnames=
    List.map
      Id_acc.name_without_prefix
      (includedids@usedids@seenids@importedids@extendedids)
  in
  let allnames=
    match refinedid with
      | None -> modsnames
      | Some(refid) -> (Id_acc.name_without_prefix refid)::modsnames
  in
    allnames
      
      
let overParse dirs filename=
  let newdirname=Filename.dirname filename in
  let newdirs=
    if 
      List.mem newdirname dirs 
    then 
      dirs
    else 
      (Filename.dirname filename)::dirs
  in
  let mchname=Filename.chop_extension (Filename.basename filename) in
    
  let overMachines=
    List.concat (List.map retrieve_all_machines newdirs) in
  let assocMachines=
    List.map 
      (fun m -> ((Id_acc.name_of (Blast_acc.get_name m)), m)) 
      overMachines 
  in 
  let startMachine=List.assoc mchname assocMachines in
    
  let rec getConnexPart connexMachines assocMachines=
    let neededMachines=
      List.fold_left 
	(fun list nameMch -> 
	   let thisNeeded=getNeededNames (snd nameMch) in
	   let notPresent=
	     List.filter 
	       (fun n -> not (List.mem_assoc n connexMachines)) 
	       thisNeeded 
	   in
	     notPresent@list
	)
	[]
	connexMachines
    in
    let gotNeededMachines=
      List.map 
	(fun x -> (x, (List.assoc x assocMachines)) ) 
	neededMachines in
    let refinements=
      List.filter 
	(fun (_, mch) -> not (Blast_acc.is_abstract_machine mch) ) 
	assocMachines 
    in
    let relevantRefinements=
      List.filter
	(fun (x, mch) -> 
	   let refinedName=Id_acc.name_of (Blast_acc.get_refined_name mch) in
	     List.mem_assoc 
	       refinedName connexMachines
	)
	refinements
    in
    let toRemove=neededMachines@(fst (List.split relevantRefinements)) in
      if toRemove=[]
	(* We have found all the refinements and the needed machines *)
      then connexMachines
      else 
	let shrinkedAssoc=
	  List.fold_left 
	    (fun l x -> List.remove_assoc x l) 
	    assocMachines 
	    toRemove 
	in
	let grownConnex=gotNeededMachines@relevantRefinements@connexMachines in
	  getConnexPart grownConnex shrinkedAssoc
  in
    
  let gotAllMachines=getConnexPart [(mchname, startMachine)] assocMachines in
    snd (List.split gotAllMachines)
      
