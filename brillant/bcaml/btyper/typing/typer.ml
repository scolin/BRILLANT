(* $Id *)

(** Capture et affichage des erreurs de typage *)

open Blast


let print_ctx () = 
  let fd =stderr in
    Format.set_formatter_out_channel (fd);
  match !Typing.exc_expr with
      Some e -> 
	Format.print_string "**** expr_ctx: "; 
	Location.oloc_print e;
	Typing.print_expr e;
	Format.print_newline ()
    | _ -> ();
	match !Typing.exc_subst with
	    Some e -> 
	      Format.print_string "**** subst_ctx: "; 
	      Location.oloc_print e;
	      Typing.print_substitution e;
	      Format.print_newline ()
	  | _ -> ()

let typed_print_err ast  = 
  let fd =stderr in
    Format.set_formatter_out_channel (fd);flush fd;
    try
      Options.expansion := true;
      Typing.of_ast ast
    with
	Except.TypeError(ty1,ty2) ->
	  Format.print_newline();
	  Format.print_string "**** type error:\n";
	  Location.oloc_print ty1;
	  Typing.print_type_B ty1;
	  Format.print_newline ();
	  Location.oloc_print ty2;
	  Typing.print_type_B ty2;
	  print_ctx ();
	  Format.print_newline();
	  EmptyTree 
      | Except.NotProduct(ty) ->
	  Format.print_newline();
	  Format.print_string "**** type error (not a product):\n";
	  Typing.print_type_B ty;	
	  Location.oloc_print ty;
	  print_ctx ();
	  Format.print_newline ();
	  EmptyTree
      | Except.NotRelation(ty) ->
	  Format.print_newline();
	  Format.print_string "**** type error (not a relation):\n";
	  Typing.print_type_B ty;
	  Location.oloc_print ty;
	  print_ctx ();
	  Format.print_newline ();
	EmptyTree
      | Except.NotPowerSet(ty) ->
	  Format.print_newline();
	  Format.print_string "**** type error (not a powerset):\n";
	  print_ctx ();
	  Location.oloc_print ty;
	  Typing.print_type_B ty;
	  Format.print_newline ();
	  EmptyTree
      | Except.BadApply(ty1,ty2) ->
	  Format.print_newline();
	  Format.print_string "**** BadApply :\n";
	  Location.oloc_print ty1;
	  Typing.print_type_B ty1;
	  Format.print_newline ();
	  Location.oloc_print ty2;
	  Typing.print_type_B ty2;
	  print_ctx ();
	  Format.print_newline();
	  EmptyTree
      | Except.BadAssign (ty) ->
	  Format.print_newline();
	  Format.print_string "**** BadAssign :\n";
	  Typing.print_type_B ty;
	  Location.oloc_print ty;
	  print_ctx ();
	  Format.print_newline ();
	  EmptyTree
      | Except.InvalidApplication(s,tys) ->
	  Format.print_newline();
	  Format.print_string "**** Invalid Application :\n";
	  print_ctx ();
	  Format.print_string s;
	  Format.print_newline ();
	  List.iter (fun ty -> Location.oloc_print ty; Typing.print_type_B ty)  tys ;
	  EmptyTree
      | Except.InternalError(e) ->
	  Format.print_newline();
	  Format.print_string "**** Internal Error :\n";
	  Typing.print_expr e;	
	  Location.oloc_print e;
	  print_ctx ();	
	  Format.print_newline ();
	  EmptyTree
      | Except.NotYetImplemented(s) ->
	  Format.print_newline();
	  Format.print_string ("**** Not yet implemented : " ^s ^ "\n");
	  print_ctx ();
	  Format.print_newline ();
	  EmptyTree
      | Except.UntypedId(id) ->
	  Format.print_newline();
	  Format.print_string "**** UntypedId :\n";
	  Typing.print_expr (ExprId id);
	  Format.print_newline ();	
	  Location.oloc_print id;
	  print_ctx ();	
	  Format.print_newline ();
	  EmptyTree
      | Except.Undeclared(s,id) ->
	  Format.print_newline();
	  Format.print_string s ;
	  Format.print_newline();
	  Format.print_string "**** Undeclared :\n";
	  Typing.print_expr (ExprId id);
	  Format.print_newline ();
	  Location.oloc_print id;
	  print_ctx ();
	  Format.print_newline ();
	  EmptyTree
      | Except.InvalidRedefinition(id) ->
	  Format.print_newline();
	  Format.print_string "****  Invalid redefinition :\n";
	  Typing.print_expr (ExprId id);	
	  print_ctx ();
	  Format.print_newline ();
	  EmptyTree
      | Except.InvalidResult(s) ->
	  Format.print_newline();
	  Format.print_string "**** Invalid Result :\n";
	  Typing.print_substitution s;	
	  print_ctx ();
	  Location.oloc_print s;
	  Format.print_newline ();
	  EmptyTree
	  ; 
	  (*MG insertion d'un code de sortie non nul *)
	  exit 1
;;

let typed_print f =
  let bf = Filename.chop_extension f in
    Options.expansion := true;
    let (_,ast) = Lecteur.analyse f in
    let tyast = typed_print_err ast in
      let fd = stdout  in
	Format.set_formatter_out_channel (fd);
	Format.print_string ("<!DOCTYPE AMN SYSTEM \"./AMN.dtd\">");
	Format.print_newline();
	Typing.print_amn (tyast) ;
	(* YP (ast); *)
	Format.print_flush (); 
	close_out fd
;;
