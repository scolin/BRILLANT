open Types
open Lexer
open Parser
open Lambda_util
open Af2_basic
open Interact
open Local
open Print
open Typing
open Pattern
open Flags

type idorexp = Id of string | Ex of expr

type new_cmd =
    Let of (string * kind * new_cmd)
  | Assume of (string * expr * new_cmd)
  | End of bool
  | Show of expr * bool
  | Cases of new_cmd list
  | By of idorexp * new_elim_option list list * new_cmd



let rec parse_exprlist tstr = match tstr with parser
    [< 'Kwd "["; 
       'Ident str ?? serror "an identifier" tstr; 
       lo = parse_with;
       'Kwd "]" ?? serror "]" tstr;
       l = parse_exprlist' >] -> 
      (match l with
	l::ls -> (NOptDf(str,lo)::l)::ls
      | [] -> [[NOptDf(str,lo)]])
  | [< e = parse_free_expr; l = parse_exprlist' >] ->
      let k = mk_Var () in
      match l with
	l::ls -> (NOptFl(e,k)::l)::ls
      | [] -> [[NOptFl(e,k)]]
and parse_exprlist' = parser
    [< 'Ident "and"; suit >] -> parse_exprlist suit
  | [< 'Ident "then"; suit >] -> []::(parse_exprlist suit)
  | [< >] -> []

and parse_with = parser
  [< 'Ident "with"; l = parse_exprlist >] -> l
| [< >] -> []

let maybe_name = parser
    [< 'Kwd "["; 'Ident s; 'Kwd "]" >] -> s
  | [< 'Ident "named"; 'Ident s >] -> s
  | [<>] -> ""

let maybe_expr = parser
    [< 'Kwd "["; 'Ident s; 'Kwd "]" >] -> Id s
  | [< e = parse_expr >] -> Ex e

let rec parse_list_aux f l = parser
    [< 'Ident "and"; l = parse_list f l >] -> l 
  | [< >] -> l
and parse_list f l = parser
    [< x = f ; l' = parse_list_aux f (x::l) >] -> l'

let parse_named_expr = parser
    [<  e = parse_free_expr; s = maybe_name >] -> e,s 

let rec parse_newcmd accept_empty strm =
  let cmd = match strm with parser
    [< 'Ident "begin"; cmd = parse_newcmd false; 'Ident "end" >] -> cmd
  | [< 'Ident ("assume" | "deduce"); l = parse_list parse_named_expr [];
       cmd = parse_newcmd true >] -> 
	 List.fold_left (fun cmd (e,s) -> Assume(s, e, cmd)) cmd l
  | [< 'Ident "let"; 
       l = parse_list (parse_bind (0,Coma (EVar 0), Semi (EVar 0))) []; 
       cmd = parse_newcmd true >] ->
      List.fold_left (fun cmd (ls,_,ass) -> 
	List.fold_left (fun cmd s ->
	  match ass with
	    Noass -> Let (s,mk_Var (),cmd)
	  | Ass t -> Let (s,t,cmd)
	  | IAss e -> Let (s,mk_Var (),Assume("", EApp(e, FVar s), cmd))) cmd ls) cmd l
  | [< 'Ident "by"; s = maybe_expr; w = parse_with; cmd = parse_newcmd false >] ->
      By(s,w,cmd)
  | [< 'Ident "show"; e = parse_free_expr; strm >] ->
      begin match strm with parser
	[<  'Ident "trivial" >] -> Show (e, true)
      | [< >] -> Show (e, false)
      end
  | [< 'Ident "trivial" >] -> End true
  | [< >] -> if accept_empty then End false else raise Stream.Failure
  in match cmd with End _ -> cmd | _ -> parse_nextcmd [cmd] strm

and parse_nextcmd cmds = parser
    [< 'Ident "then"; cmd' = parse_newcmd false; l = parse_nextcmd (cmd'::cmds) >] ->
      l
  | [< >] -> 
      match cmds with
	[] -> assert false
      | [c] -> c
      | l -> Cases l

let interpret_newcmd cmd gl st = 
  new_cmd_opt := Some [];
  let lemmas = ref [] in
  let goal = gl.concl in
  let rec fn = function
      End b -> [[], goal, b]
    | Show (e,b) -> [[], e, b]
    | Cases l -> List.flatten (List.map fn l)
    | Let (s,k,l) ->
	List.map (fun ls,e, b -> s::ls, 
	  EApp(EAtom(forall_obj, [k]),EAbs(s,e,k)), b) 
	  (fn l)
    | By(s,w,l) ->
	begin
	  let s = match s with
	    Id s -> s
	  | Ex e ->
	      let rec gn = function
		  [] -> raise (Ill_rule "by failed")
		| (s,(e',_,_,_,_))::_ when equal_expr e e' -> s
		| _::l -> gn l
	      in gn gl.hyp
	  in
	  match !new_cmd_opt with
	    None -> assert false
	  | Some opts -> new_cmd_opt := Some ((s,w)::opts)
	end;
	begin
	  match s with 
	    Id s ->
	      if not (List.mem_assoc s gl.hyp) then lemmas := s::!lemmas
	  | _ -> ()
	end;
	fn l
    | Assume(s,h,l) ->
	List.map (fun ls,e, b -> 
	  s::ls, EApp(EApp(EAtom(arrow_obj,[]),h),e), b) (fn l)
  in
  try 
    let l = fn cmd in
    let f = List.fold_left
	(fun e (_,g,b) -> EApp(EApp(EAtom(arrow_obj,[]),g),e)) goal l in 
    let f = 
      try
      bind_free false 0 [] f 
      with Unbound s -> raise (Cant_bind [s])
    in
    let tri = {nlim = !trdepth; eqlvl = !eqdepth; 
               	from_trivial = false; first_order = false;
	       auto_elim = true; eqflvl = !eqflvl}  in
    let (gl1, st1), (gl2, st2) = 
      match rule_use true tri "NCMD" f gl st with
	[c1;c2],[] -> c1,c2
      | _ -> assert false
    in
    print_goal false 0 0 gl1;
    let len = List.length l in
    let names = let x = ref 0 in List.map (fun _ -> incr x; ("NCMD#" ^ string_of_int !x)) l in
    let uses = List.fold_left (fun r s ->
      compose_rule r (rule_use false tri s (aobj (sym_get s)))) no_rule !lemmas  in
    let _, nl = compose_rule uses (compose_rule (rule_intro (ref false) tri (Names names)) 
	(rule_trivial true [] [] tri)) gl1 st1 in
    let hyp = aobj (List.assoc "NCMD" gl2.local.caps_def) in
    let gls, nl' =
      rule_elim false tri false false false [] len hyp gl2 st2 in
    let gls = List.map
	(function gl, st ->
	  match rule_rm true ["NCMD"] gl st with
	    [gl,st], [] -> gl, st | _ -> assert false) gls in
    let r =
      List.fold_left2 (
      fun (gls,nls) (gl, st) (names, _, try_trivial) ->
	let gl,st as c= 
	  match rule_intro (ref false) tri (Names names) gl st with
	    [gl,st], [] -> gl, st | _ -> assert false
	in
	if try_trivial then
	  gls, snd (compose_rule uses (rule_trivial true [] [] tri) gl st) @ nls
	else
	  (c::gls), nls)
	([], nl'@nl) (List.rev gls) l 
    in
    new_cmd_opt := None;
    r
  with e -> 
    new_cmd_opt := None;
    raise e
