open Bparser

(* This file contains all machinery for handling definitions *)

exception EmptyDefinition
exception MalformedDefinition

type definition_shape =
  | Definition_declaration
  | Definition_local_inclusion
  | Definition_standard_inclusion
  | Definition_incomplete
  | Definition_empty

type definition_full = {
  name : string;
  parameters : string list;
  body : Bparser.token list;
}

type definition =
  | Declaration of definition_full
  | Local_inclusion of string
  | Standard_inclusion of string

(* Tells if it is a forbidden keyword to use in a definition *)

let is_forbidden token =
  match token with
 | B_MACHINE(_)
 | B_REFINEMENT(_)
 | B_IMPLEMENTATION(_)
 | B_REFINES(_)
 | B_DEFINITIONS(_)
 | B_IMPORTS(_)
 | B_SEES(_)
 | B_INCLUDES(_)
 | B_USES(_)
 | B_EXTENDS(_)
 | B_PROMOTES(_)
 | B_SETS(_)
 | B_ABSTRACT_CONSTANTS(_)
 | B_CONCRETE_CONSTANTS(_)
 | B_VISIBLE_CONSTANTS(_)  (* Addition wrt the B reference manual (BRM) *)
 | B_HIDDEN_CONSTANTS(_) (* Addition wrt the BRM *)
 | B_CONSTANTS(_)
 | B_VALUES(_)
 | B_ABSTRACT_VARIABLES(_)
 | B_VARIABLES(_)
 | B_CONCRETE_VARIABLES(_)
 | B_VISIBLE_VARIABLES(_) (* Addition wrt the BRM *)
 | B_HIDDEN_VARIABLES(_) (* Addition wrt the BRM *)
 | B_INVARIANT(_)
 | B_ASSERTIONS(_)
 | B_INITIALISATION(_)
 | B_OPERATIONS(_)
 | B_LOCAL_OPERATIONS(_) (* Addition wrt the BRM *)
     -> true
 | _ -> false


(* Separates the given list of lexemes into (no_defs, only_defs) where
   [no_defs] is the given list without all lexemes belonging to
   definitions and [only_defs] is the list of all lexemes belonging to
   definitions. This functions takes into account several definitions
   clauses, provided they are not following one another (forbidden by
   the BRM anyway. The order on the returned lists of lexemes is
   preserved *)
let extract_definitions lexemes =
  let rec aux_extract no_defs only_defs inside lexlist =
    match lexlist with
      | [] -> (List.rev no_defs, List.rev only_defs)
      | head_lexeme::other_lexemes ->
	if inside
	then
	  if is_forbidden head_lexeme
	  then aux_extract (head_lexeme::no_defs) only_defs false other_lexemes
	  else aux_extract no_defs (head_lexeme::only_defs) true other_lexemes
	else
	  match head_lexeme with
	    | B_DEFINITIONS(_) ->
	      aux_extract no_defs only_defs true other_lexemes
	    | _ ->
	      aux_extract (head_lexeme::no_defs) only_defs false other_lexemes
  in
  aux_extract [] [] false lexemes


(* This function analyses the given list of lexemes to see what
   definition_shape it looks like *)
let shape_of_definition deflexemes =
  let is_double_equal = function
    | B_double_equal(_) -> true
    | _ -> false
  in
  match deflexemes with
    | [] -> Definition_empty
    | [B_STRING(_)] -> Definition_local_inclusion
    | [B_less(_); B_IDENTIFIER(_); B_greater(_)] ->
(* This limits filenames to B identifiers here, but can be quite
   easily extended *)
      Definition_standard_inclusion
    | _ ->
      if List.exists is_double_equal deflexemes
      then Definition_declaration
      else Definition_incomplete


let filename_from_definition lexemes =
  match lexemes with
    | [B_less(_); B_IDENTIFIER(filename); B_greater(_)] -> filename
    | [B_STRING(filename)] -> filename
    | _ -> raise MalformedDefinition


let rec finalize_declaration lexemes =
  match lexemes with
    | B_IDENTIFIER(id)::params_or_dbequal -> parse_after_defid params_or_dbequal id
    | _ -> raise MalformedDefinition
and parse_after_defid lexemes id =
  match lexemes with
    | B_PARENOPEN(_)::params -> parse_def_parameters params id []
    | B_double_equal(_)::body -> parse_def_body lexemes id []
    | _ -> raise MalformedDefinition
(* Careful : the acc_params must be reversed at the end *)
and parse_def_parameters lexemes id acc_params =
  match lexemes with
    | B_IDENTIFIER(x)::restparams -> bypass_comma restparams id (x::acc_params)
    | _ -> raise MalformedDefinition
and bypass_comma lexemes id acc_params =
  match lexemes with
    | B_comma(_)::restparams -> parse_def_parameters restparams id acc_params
    | B_PARENCLOSE(_)::dbeq_body -> parse_def_body dbeq_body id (List.rev acc_params)
    | _ -> raise MalformedDefinition
and parse_def_body lexemes id params =
  match lexemes with
    | B_double_equal(_)::body -> { name = id; parameters = params; body = body }
    | _ -> raise MalformedDefinition

(* This function returns several list of lexemes : each list of
   lexemes corresponds to a single definition declaration, be it a
   definition or a definition file inclusion. This function works in
   reverse so as to avoid the "dangling ;" problem *)
let rec aux_split accdefs current_def lexlist =
  match lexlist with
    | [] ->
      begin
	match (attempt_shaping current_def) with
	  | None -> raise MalformedDefinition
	  | Some(new_def) -> new_def::accdefs
      end
    | h::t ->
      match h with
	| B_semicolon(_) ->
	  begin
	    match (attempt_shaping current_def) with
	      | None -> aux_split accdefs (h::current_def) t
	      | Some(new_def) -> aux_split (new_def::accdefs) [] t
	  end
	| _ -> aux_split accdefs (h::current_def) t

and attempt_shaping lexemes =
  match (shape_of_definition lexemes) with
    | Definition_declaration ->
      Some(Declaration(finalize_declaration lexemes))
    | Definition_local_inclusion ->
      Some(Local_inclusion(filename_from_definition lexemes))
    | Definition_standard_inclusion ->
      Some(Standard_inclusion(filename_from_definition lexemes))
    | Definition_incomplete -> None
    | Definition_empty -> raise EmptyDefinition


let split_definitions deflexemes = aux_split [] [] deflexemes
