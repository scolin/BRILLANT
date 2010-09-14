{
  open Bparser
  (* little helpers *)

  let get t   =
    let s = Lexing.lexeme t in
      (* MG  print_string (s^" ") ; flush stdout ;  *)
    s


  let strconst      = ref ""
  let storeStr s    = strconst := s
  let getStr ()     = !strconst

  let init = [
    "MACHINE",           B_MACHINE("MACHINE");
    "REFINEMENT",        B_REFINEMENT("REFINEMENT");
    "IMPLEMENTATION",    B_IMPLEMENTATION("IMPLEMENTATION");
    "REFINES",           B_REFINES("REFINES");
    "CONSTRAINTS",       B_CONSTRAINTS("CONSTRAINTS");
    "SEES",              B_SEES("SEES");
    "SETS",              B_SETS("SETS");
    "CONSTANTS",         B_CONSTANTS("CONSTANTS");
    "PROPERTIES",        B_PROPERTIES("PROPERTIES");
    "INCLUDES",          B_INCLUDES("INCLUDES");
    "PROMOTES",          B_PROMOTES("PROMOTES");
    "EXTENDS",           B_EXTENDS("EXTENDS");
    "USES",              B_USES("USES");
    "VARIABLES",         B_VARIABLES("VARIABLES");
    "HIDDEN_VARIABLES",  B_HIDDEN_VARIABLES("HIDDEN_VARIABLES");
    "VISIBLE_VARIABLES", B_VISIBLE_VARIABLES("VISIBLE_VARIABLES");
    "CONCRETE_VARIABLES",B_CONCRETE_VARIABLES("CONCRETE_VARIABLES");
    "ABSTRACT_VARIABLES",B_ABSTRACT_VARIABLES("ABSTRACT_VARIABLES");
    "VISIBLE_CONSTANTS", B_VISIBLE_CONSTANTS("VISIBLE_CONSTANTS");
    "CONCRETE_CONSTANTS",B_CONCRETE_CONSTANTS("CONCRETE_CONSTANTS");
    "ABSTRACT_CONSTANTS",B_ABSTRACT_CONSTANTS("ABSTRACT_CONSTANTS");
    "HIDDEN_CONSTANTS",  B_HIDDEN_CONSTANTS("HIDDEN_CONSTANTS");
    "INVARIANT",         B_INVARIANT("INVARIANT");
    "ASSERTIONS",        B_ASSERTIONS("ASSERTIONS");
    "INITIALISATION",    B_INITIALISATION("INITIALISATION");
    "LOCAL_OPERATIONS",  B_LOCAL_OPERATIONS("LOCAL_OPERATIONS");
    "OPERATIONS",        B_OPERATIONS("OPERATIONS");
    "IMPORTS",           B_IMPORTS("IMPORTS");
    "DEFINITIONS",       B_DEFINITIONS("DEFINITIONS");
    "VALUES",            B_VALUES("VALUES");
    "ANY",               B_ANY("ANY");
    "or",                B_or("or");
    "not",               B_not("not");
    "skip",              B_SKIP("SKIP");
    "BEGIN",             B_BEGIN("BEGIN");
    "PRE",               B_PRE("PRE");
    "IF",                B_IF("IF");
    "THEN",              B_THEN("THEN");
    "ELSIF",             B_ELSIF("ELSIF");
    "ELSE",              B_ELSE("ELSE");
    "ASSERT",            B_ASSERT("ASSERT");
    "WHERE",             B_WHERE("WHERE");
    "LET",               B_LET("LET");
    "BE",                B_BE("BE");
    "IN",                B_IN("IN");
    "CHOICE",            B_CHOICE("CHOICE");
    "OR",                B_OR("OR");
    "SELECT",            B_SELECT("SELECT");
    "WHEN",              B_WHEN("WHEN");
    "CASE",              B_CASE("CASE");
    "OF",                B_OF("OF");
    "EITHER",            B_EITHER("EITHER");
    "VAR",               B_VAR("VAR");
    "WHILE",             B_WHILE("WHILE");
    "DO",                B_DO("DO");
    "VARIANT",           B_VARIANT("VARIANT");
    "BOOL",              B_BOOL("BOOL");
    "NAT",               B_NAT("NAT");
    "NAT1",              B_NATONE("NAT1");
    "NATURAL",           B_NATURAL("NATURAL");
    "NATURAL1",          B_NATURALONE("NATURAL1");
    "INT",               B_INT("INT");
    "INTEGER",           B_INTEGER("INTEGER");
    "TRUE",              B_true("TRUE");
    "FALSE",             B_false("FALSE");
    "POW",               B_POW("POW");
    "FIN",               B_FIN("FIN");
    "POW1",              B_POWONE("POW1");
    "FIN1",              B_FINONE("FIN1");
    "inter",             B_inter("inter");
    "union",             B_union("union");
    "UNION",             B_UNION("UNION");
    "INTER",             B_INTER("INTER");
    "id",                B_id("id");
    "dom",               B_dom("dom");
    "cod",               B_cod("cod");
    "ran",               B_ran("ran");
    "closure",           B_closure("closure");
    "closure1",          B_closureone("closure1");
    "card",              B_card("card");
    "max",               B_max("max");
    "min",               B_min("min");
    "pred",              B_pred("pred");
    "succ",              B_succ("succ");
    "mod",               B_mod("mod");
    "SIGMA",             B_SIGMA("SIGMA");
    "PI",                B_PI("PI");
    "seq",               B_seq("seq");
    "iseq",              B_iseq("iseq");
    "seq1",              B_seqone("seq1");
    "iseq1",             B_iseqone("iseq1");
    "perm",              B_perm("perm");
    "conc",              B_conc("conc");
    "front",             B_front("front");
    "tail",              B_tail("tail");
    "first",             B_first("first");
    "last",              B_last("last");
    "size",              B_size("size");
    "rev",               B_rev("rev");
    "fnc",               B_fnc("fnc");
    "rel",               B_rel("rel");
    "bool",              B_bool("bool");
    "END",               B_END("END");
    "MAXINT",            B_MAXINT("MAXINT");
    "MININT",            B_MININT("MININT");
    "tree",              B_tree("tree");
  ]


  let keyword_table =
    let tbl = Hashtbl.create (List.length init) in
    (
      List.iter (fun (key, data) -> Hashtbl.add tbl key data) init;
      tbl
    )

}

rule token = parse
  | [' ' '\t']	{token lexbuf}
  | ['\n']      {token lexbuf}
  | "\r\n"      {token lexbuf}
  | "/*"        {comment lexbuf}
  |"\""         {storeStr "" ; string lexbuf}
  | "=="        {B_double_equal(get lexbuf)}
  | "-"         {B_minus(get lexbuf)}
  | "\\"        {B_setminus(get lexbuf)}
  | "+"         {B_plus(get lexbuf)}
  | "**"        {B_power(get lexbuf)}
  | "*"         {B_mul(get lexbuf)}
  | "/"         {B_div(get lexbuf)}
  | "="         {B_equal(get lexbuf)}
  | "&"         {B_conjonction(get lexbuf)}
  | "<"         {B_less(get lexbuf)}
  | ">"         {B_greater(get lexbuf)}
  | ","         {B_comma(get lexbuf)}
  | ";"         {B_semicolon(get lexbuf)}
  | ":"         {B_in(get lexbuf)}
  | "::"        {B_setin(get lexbuf)}
  | "<=>"       {B_equivalence(get lexbuf)}
  | "<:"        {B_subset(get lexbuf)}
  | "/<:"       {B_notsubset(get lexbuf)}
  | "=>"        {B_implies(get lexbuf)}
  | "<<:"       {B_strictsubset(get lexbuf)}
  | "/<<:"      {B_notstrictsubset(get lexbuf)}
  | "/:"        {B_notin(get lexbuf)}
  | "/="        {B_notequal(get lexbuf)}
  | "<="        {B_lessorequal(get lexbuf)}
  | ">="        {B_greaterorequal(get lexbuf)}
  | "("         {B_PARENOPEN(get lexbuf)}
  | ")"         {B_PARENCLOSE(get lexbuf)}
  | "><"        {B_cartesianprod(get lexbuf)}
  | "+->"       {B_partialfunc(get lexbuf)}
  | "<->"       {B_relation(get lexbuf)}
  | "-->"       {B_totalfunc(get lexbuf)}
  | ">+>"       {B_partialinject(get lexbuf)}
  | ">->"       {B_totalinject(get lexbuf)}
  | "+->>"      {B_partialsurject(get lexbuf)}
  | "-->>"      {B_totalsurject(get lexbuf)}
  | ">->>"      {B_bijection(get lexbuf)}
  | ">+>>"      {B_partialbij(get lexbuf)}
  | "<--"       {B_operationsig(get lexbuf)}
  | ":="        {B_simplesubst(get lexbuf)}
  | "["         {B_BRACKOPEN(get lexbuf)}
  | "]"         {B_BRACKCLOSE(get lexbuf)}
  | "||"        {B_parallelcomp(get lexbuf)}
  | "|->"       {B_mapletorpair(get lexbuf)}
  | "<|"        {B_domainrestrict(get lexbuf)}
  | "|>"        {B_rangerestrict(get lexbuf)}
  | "<<|"       {B_domainsubstract(get lexbuf)}
  | "|>>"       {B_rangesubstract(get lexbuf)}
  | "<+"        {B_overrideforward(get lexbuf)}
  | "+>"        {B_overridebackward(get lexbuf)}
  | "(><)"      {B_relprod(get lexbuf)}
  | "^"         {B_concatseq(get lexbuf)}
  | "->"        {B_prependseq(get lexbuf)}
  | "<-"        {B_appendseq(get lexbuf)}
  | "/|\\"      {B_prefixseq(get lexbuf)}
  | "\\|/"      {B_suffixseq(get lexbuf)}
  | ".."        {B_natsetrange(get lexbuf)}
  | "\\/"       {B_unionsets(get lexbuf)}
  | "/\\"       {B_intersectionsets(get lexbuf)}
  | "%"         {B_lambda(get lexbuf)}
  | "{}"        {B_emptyset(get lexbuf)}
  | "<>"        {B_seqempty(get lexbuf)}
  | "[]"        {B_seqempty(get lexbuf)}
  | "."         {B_point(get lexbuf)}
  | "|"         {B_such(get lexbuf)}
  | "!"         {B_forall(get lexbuf)}
  | "#"         {B_exists(get lexbuf)}
  | "~"         {B_tilde(get lexbuf)}
  | "{"         {B_CURLYOPEN(get lexbuf)}
  | "}"         {B_CURLYCLOSE(get lexbuf)}
(* TODO: treat prj1 and prj2 through the keyword table ? *)
  | "prj1"      {B_prjone(get lexbuf)}
  | "prj2"      {B_prjtwo(get lexbuf)}
  | ['a'-'z' 'A'-'Z' '_'] (['a'-'z' 'A'-'Z' '_' '0'-'9' '$'] | '.'['a'-'z' 'A'-'Z' '_' '0'-'9' '$']) *
      {   let s = get lexbuf in
	  try
	    Hashtbl.find keyword_table s
	  with Not_found -> B_IDENTIFIER s
      }
  |['0'-'9']+	{B_NUMBER(get lexbuf)}
  | eof         {EOF}

and comment = parse
  | "*/"  {token lexbuf  }
  | eof   {Error.error "unterminated comment"}
  | _     {comment lexbuf}

and string = parse
  | [^ '"']+   	{storeStr (get lexbuf); string lexbuf}
  | '"'		{B_STRING(getStr())}
  | eof		{Error.error "unterminated string"}
  | _		{Error.error "illegal char in string"}

{
(* Here follow some handy functions, needed e.g. for definitions *)

(* Useful for debugging lexing-related problems in general,
   definitions in particular. Obsoletes debug.ml *)
  let string_of_lexeme lexeme =
    match lexeme with
      | EOF -> "EOF"
      | B_NUMBER(s) -> "B_NUMBER:" ^ s
      | B_STRING(s) -> "B_STRING:" ^ s
      | B_IDENTIFIER(s) -> "B_IDENTIFIER: " ^ s
      | B_MACHINE(s) -> "B_MACHINE: " ^ s
      | B_CONSTRAINTS(s) -> "B_CONSTRAINTS: " ^ s
      | B_SEES(s) -> "B_SEES: " ^ s
      | B_SETS(s) -> "B_SETS: " ^ s
      | B_CONSTANTS(s) -> "B_CONSTANTS: " ^ s
      | B_CONCRETE_CONSTANTS(s) -> "B_CONCRETE_CONSTANTS: " ^ s
      | B_ABSTRACT_CONSTANTS(s) -> "B_ABSTRACT_CONSTANTS: " ^ s
      | B_VISIBLE_CONSTANTS(s) -> "B_VISIBLE_CONSTANTS: " ^ s
      | B_HIDDEN_CONSTANTS(s) -> "B_HIDDEN_CONSTANTS: " ^ s
      | B_PROPERTIES(s) -> "B_PROPERTIES: " ^ s
      | B_INCLUDES(s) -> "B_INCLUDES: " ^ s
      | B_PROMOTES(s) -> "B_PROMOTES: " ^ s
      | B_EXTENDS(s) -> "B_EXTENDS: " ^ s
      | B_USES(s) -> "B_USES: " ^ s
      | B_VARIABLES(s) -> "B_VARIABLES: " ^ s
      | B_CONCRETE_VARIABLES(s) -> "B_CONCRETE_VARIABLES: " ^ s
      | B_ABSTRACT_VARIABLES(s) -> "B_ABSTRACT_VARIABLES: " ^ s
      | B_VISIBLE_VARIABLES(s) -> "B_VISIBLE_VARIABLES: " ^ s
      | B_HIDDEN_VARIABLES(s) -> "B_HIDDEN_VARIABLES: " ^ s
      | B_INVARIANT(s) -> "B_INVARIANT: " ^ s
      | B_INITIALISATION(s) -> "B_INITIALISATION: " ^ s
      | B_LOCAL_OPERATIONS(s) -> "B_LOCAL_OPERATIONS: " ^ s
      | B_OPERATIONS(s) -> "B_OPERATIONS: " ^ s
      | B_REFINEMENT(s) -> "B_REFINEMENT: " ^ s
      | B_REFINES(s) -> "B_REFINES: " ^ s
      | B_IMPLEMENTATION(s) -> "B_IMPLEMENTATION: " ^ s
      | B_IMPORTS(s) -> "B_IMPORTS: " ^ s
      | B_DEFINITIONS(s) -> "B_DEFINITIONS: " ^ s
      | B_VALUES(s) -> "B_VALUES: " ^ s
      | B_ASSERTIONS(s) -> "B_ASSERTIONS: " ^ s
      | B_or(s) -> "B_or: " ^ s
      | B_setminus(s) -> "B_setminus: " ^ s
      | B_not(s) -> "B_not: " ^ s
      | B_SKIP(s) -> "B_SKIP: " ^ s
      | B_BEGIN(s) -> "B_BEGIN: " ^ s
      | B_PRE(s) -> "B_PRE: " ^ s
      | B_IF(s) -> "B_IF: " ^ s
      | B_THEN(s) -> "B_THEN: " ^ s
      | B_ELSIF(s) -> "B_ELSIF: " ^ s
      | B_ELSE(s) -> "B_ELSE: " ^ s
      | B_ASSERT(s) -> "B_ASSERT: " ^ s
      | B_ANY(s) -> "B_ANY: " ^ s
      | B_WHERE(s) -> "B_WHERE: " ^ s
      | B_LET(s) -> "B_LET: " ^ s
      | B_BE(s) -> "B_BE: " ^ s
      | B_IN(s) -> "B_IN: " ^ s
      | B_CHOICE(s) -> "B_CHOICE: " ^ s
      | B_OR(s) -> "B_OR: " ^ s
      | B_SELECT(s) -> "B_SELECT: " ^ s
      | B_WHEN(s) -> "B_WHEN: " ^ s
      | B_CASE(s) -> "B_CASE: " ^ s
      | B_OF(s) -> "B_OF: " ^ s
      | B_EITHER(s) -> "B_EITHER: " ^ s
      | B_VAR(s) -> "B_VAR: " ^ s
      | B_WHILE(s) -> "B_WHILE: " ^ s
      | B_DO(s) -> "B_DO: " ^ s
      | B_VARIANT(s) -> "B_VARIANT: " ^ s
      | B_NAT(s) -> "B_NAT: " ^ s
      | B_NATONE(s) -> "B_NATONE: " ^ s
      | B_NATURAL(s) -> "B_NATURAL: " ^ s
      | B_NATURALONE(s) -> "B_NATURALONE: " ^ s
      | B_INT(s) -> "B_INT: " ^ s
      | B_INTEGER(s) -> "B_INTEGER: " ^ s
      | B_false(s) -> "B_false: " ^ s
      | B_true(s) -> "B_true: " ^ s
      | B_POW(s) -> "B_POW: " ^ s
      | B_FIN(s) -> "B_FIN: " ^ s
      | B_POWONE(s) -> "B_POWONE: " ^ s
      | B_FINONE(s) -> "B_FINONE: " ^ s
      | B_union(s) -> "B_union: " ^ s
      | B_inter(s) -> "B_inter: " ^ s
      | B_UNION(s) -> "B_UNION: " ^ s
      | B_INTER(s) -> "B_INTER: " ^ s
      | B_id(s) -> "B_id: " ^ s
      | B_dom(s) -> "B_dom: " ^ s
      | B_cod(s) -> "B_cod: " ^ s
      | B_ran(s) -> "B_ran: " ^ s
      | B_iterate(s) -> "B_iterate: " ^ s
      | B_closure(s) -> "B_closure: " ^ s
      | B_closureone(s) -> "B_closureone: " ^ s
      | B_card(s) -> "B_card: " ^ s
      | B_max(s) -> "B_max: " ^ s
      | B_min(s) -> "B_min: " ^ s
      | B_mod(s) -> "B_mod: " ^ s
      | B_SIGMA(s) -> "B_SIGMA: " ^ s
      | B_PI(s) -> "B_PI: " ^ s
      | B_seq(s) -> "B_seq: " ^ s
      | B_iseq(s) -> "B_iseq: " ^ s
      | B_seqone(s) -> "B_seqone: " ^ s
      | B_iseqone(s) -> "B_iseqone: " ^ s
      | B_perm(s) -> "B_perm: " ^ s
      | B_conc(s) -> "B_conc: " ^ s
      | B_front(s) -> "B_front: " ^ s
      | B_tail(s) -> "B_tail: " ^ s
      | B_first(s) -> "B_first: " ^ s
      | B_last(s) -> "B_last: " ^ s
      | B_size(s) -> "B_size: " ^ s
      | B_rev(s) -> "B_rev: " ^ s
      | B_bool(s) -> "B_bool: " ^ s
      | B_END(s) -> "B_END: " ^ s
      | B_minus(s) -> "B_minus: " ^ s
      | B_tilde(s) -> "B_tilde: " ^ s
      | B_plus(s) -> "B_plus: " ^ s
      | B_power(s) -> "B_power: " ^ s
      | B_concatseq(s) -> "B_concatseq: " ^ s
      | B_mul(s) -> "B_mul: " ^ s
      | B_div(s) -> "B_div: " ^ s
      | B_equal(s) -> "B_equal: " ^ s
      | B_conjonction(s) -> "B_conjonction: " ^ s
      | B_less(s) -> "B_less: " ^ s
      | B_greater(s) -> "B_greater: " ^ s
      | B_comma(s) -> "B_comma: " ^ s
      | B_semicolon(s) -> "B_semicolon: " ^ s
      | B_in(s) -> "B_in: " ^ s
      | B_setin(s) -> "B_setin: " ^ s
      | B_equivalence(s) -> "B_equivalence: " ^ s
      | B_subset(s) -> "B_subset: " ^ s
      | B_notsubset(s) -> "B_notsubset: " ^ s
      | B_implies(s) -> "B_implies: " ^ s
      | B_strictsubset(s) -> "B_strictsubset: " ^ s
      | B_notstrictsubset(s) -> "B_notstrictsubset: " ^ s
      | B_notin(s) -> "B_notin: " ^ s
      | B_notequal(s) -> "B_notequal: " ^ s
      | B_lessorequal(s) -> "B_lessorequal: " ^ s
      | B_greaterorequal(s) -> "B_greaterorequal: " ^ s
      | B_relation(s) -> "B_relation: " ^ s
      | B_rel(s) -> "B_rel: " ^ s
      | B_fnc(s) -> "B_fnc: " ^ s
      | B_cartesianprod(s) -> "B_cartesianprod: " ^ s
      | B_totalfunc(s) -> "B_totalfunc: " ^ s
      | B_partialfunc(s) -> "B_partialfunc: " ^ s
      | B_totalsurject(s) -> "B_totalsurject: " ^ s
      | B_partialsurject(s) -> "B_partialsurject: " ^ s
      | B_totalinject(s) -> "B_totalinject: " ^ s
      | B_partialinject(s) -> "B_partialinject: " ^ s
      | B_partialbij(s) -> "B_partialbij: " ^ s
      | B_bijection(s) -> "B_bijection: " ^ s
      | B_operationsig(s) -> "B_operationsig: " ^ s
      | B_simplesubst(s) -> "B_simplesubst: " ^ s
      | B_CURLYOPEN(s) -> "B_CURLYOPEN: " ^ s
      | B_CURLYCLOSE(s) -> "B_CURLYCLOSE: " ^ s
      | B_PARENOPEN(s) -> "B_PARENOPEN: " ^ s
      | B_PARENCLOSE(s) -> "B_PARENCLOSE: " ^ s
      | B_BRACKOPEN(s) -> "B_BRACKOPEN: " ^ s
      | B_BRACKCLOSE(s) -> "B_BRACKCLOSE: " ^ s
      | B_parallelcomp(s) -> "B_parallelcomp: " ^ s
      | B_mapletorpair(s) -> "B_mapletorpair: " ^ s
      | B_domainrestrict(s) -> "B_domainrestrict: " ^ s
      | B_rangerestrict(s) -> "B_rangerestrict: " ^ s
      | B_domainsubstract(s) -> "B_domainsubstract: " ^ s
      | B_rangesubstract(s) -> "B_rangesubstract: " ^ s
      | B_overrideforward(s) -> "B_overrideforward: " ^ s
      | B_overridebackward(s) -> "B_overridebackward: " ^ s
      | B_relprod(s) -> "B_relprod: " ^ s
      | B_prependseq(s) -> "B_prependseq: " ^ s
      | B_appendseq(s) -> "B_appendseq: " ^ s
      | B_prefixseq(s) -> "B_prefixseq: " ^ s
      | B_suffixseq(s) -> "B_suffixseq: " ^ s
      | B_natsetrange(s) -> "B_natsetrange: " ^ s
      | B_unionsets(s) -> "B_unionsets: " ^ s
      | B_intersectionsets(s) -> "B_intersectionsets: " ^ s
      | B_lambda(s) -> "B_lambda: " ^ s
      | B_emptyset(s) -> "B_emptyset: " ^ s
      | B_seqempty(s) -> "B_seqempty: " ^ s
      | B_point(s) -> "B_point: " ^ s
      | B_such(s) -> "B_such: " ^ s
      | B_forall(s) -> "B_forall: " ^ s
      | B_exists(s) -> "B_exists: " ^ s
      | B_double_equal(s) -> "B_double_equal: " ^ s
      | B_MAXINT(s) -> "B_MAXINT: " ^ s
      | B_MININT(s) -> "B_MININT: " ^ s
      | B_prjone(s) -> "B_prjone: " ^ s
      | B_prjtwo(s) -> "B_prjtwo: " ^ s
      | B_succ(s) -> "B_succ: " ^ s
      | B_pred(s) -> "B_pred: " ^ s
      | B_tree(s) -> "B_tree: " ^ s
      | B_btree(s) -> "B_btree: " ^ s
      | B_top(s) -> "B_top: " ^ s
      | B_sons(s) -> "B_sons: " ^ s
      | B_prefix(s) -> "B_prefix: " ^ s
      | B_postfix(s) -> "B_postfix: " ^ s
      | B_sizet(s) -> "B_sizet: " ^ s
      | B_mirror(s) -> "B_mirror: " ^ s
      | B_rank(s) -> "B_rank: " ^ s
      | B_father(s) -> "B_father: " ^ s
      | B_subtree(s) -> "B_subtree: " ^ s
      | B_arity(s) -> "B_arity: " ^ s
      | B_left(s) -> "B_left: " ^ s
      | B_right(s) -> "B_right: " ^ s
      | B_infix(s) -> "B_infix: " ^ s
      | B_BOOL(s) -> "B_BOOL: " ^ s

let string_of_lexemes lexemes =
  String.concat "\n"
    (List.map string_of_lexeme lexemes)

(* This function consumes everything in the lexing buffer so as to
   produce a list of lexemes whose definitions can then be expanded *)
let lexemize lexbuf =
  let rec aux_parse acc =
    let new_token = token lexbuf in
    if new_token = EOF
    then List.rev acc
    else aux_parse (new_token::acc)
  in
  aux_parse []

let lexemize_chan chan = lexemize (Lexing.from_channel chan)

let lexemize_file file =
  let fh = open_in file in
  let lexemes = lexemize_chan fh in
  let () = close_in fh in
  lexemes

let lexemize_string str = lexemize (Lexing.from_string str)

(* This function builds a "false" Lexer from a list of lexemes so that
   the parser can be called upon it. This is needed by the somewhat old
   interface of ocamlyacc *)
let build_dummy_lexer lexemes =
  let dummy_lexbuf = Lexing.from_string "" in
  let my_lexemes = ref lexemes in
  let next_token (dummy_lexbuf: Lexing.lexbuf) =
    match !my_lexemes with
      | [] -> EOF
      | s::t ->
	begin
	  my_lexemes := t;
	  s
	end
  in
  (next_token, dummy_lexbuf)

}
