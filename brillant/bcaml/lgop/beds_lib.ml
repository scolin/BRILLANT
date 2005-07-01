

open Po_adt 



(* fonction qui renvoie deux predicats associés par l'opérateur op *) 
let mk_PredBin (op,pred1,pred2) =
  Blast.PredBin(op,pred1,pred2)
    


(* fonction qui transforme un prédicat en expression *)
let mk_pred_to_expr pred =
  Blast.ExprPred(pred)
    

(* fonction affiche une EDS *)
(* A enrichir avec la sauvegarde fichier *)          
let expr_to_string expr = "A revoir ... MG"

(*MG
  let module Tg = Text_gen.TextGen(MacrosTXT) in
  let module Pg = Pretty_gen.PrettyGen(Tg) in
  let module Bg = Blast_gen.BlastGen(Pg) in
  let pretty_print = Tg.dump_box (Bg.bg_expr expr) in
  pretty_print
*)
  
 
module OrderedString=
  struct
    type t=string
    let compare=compare
  end

module StringMap=Map.Make(OrderedString)

let unique_numbering= ref StringMap.empty

let get_number filename=
  try
    let numb=StringMap.find filename !unique_numbering in
    unique_numbering := StringMap.add filename (numb+1) !unique_numbering;
    (numb+1)
  with 
    Not_found ->
      unique_numbering := StringMap.add filename 1 !unique_numbering;
      1

   
(* fonction qui genere les EDS à partir d'un prédicat et
   prend une description de cette génération *)
let eds_generate description eds_gen expr filename destdir =

 (* let destdir = !(Gop_main.output_directory) in *)
  
  let projdir=destdir ^ (Bfile.project filename) in 
  Bfile.simpleMkdir projdir;
  
  let fulldir = projdir ^ "/eds/" in   
  Bfile.simpleMkdir fulldir;
  
  let thedir = fulldir ^ (Bfile.root_name filename) in 
  Bfile.simpleMkdir thedir ;
  
  let edsnumber=Printf.sprintf "%05i" (get_number filename) in

  let eds_file_path = thedir ^"/"^ description ^ "-" ^ edsnumber ^ ".eds" in

  let cout = open_out eds_file_path
  in
  (
   try
     let expr_sortie = (eds_gen expr) in
     output_string cout (expr_to_string expr_sortie)
   with
   | _ -> Error.debug ("Erreur dans les EDS ....")
  );
    close_out cout
    
    
let basic_path () = 
  try
    Sys.getenv "BASICS_PATH"      
  with
      _ ->  Error.env_variable "BASICS_PATH"



let basic_name file_path =
  (basic_path () ^"/"^(Bfile.base_name file_path))


let retrieve_ast_from filename=
  (*  Error.debug ("Retrieving"^filename) ;*)
  try  
    let cin = 
      if Bfile.isBfile filename
      then open_in filename
      else 
	let basic_file = basic_name filename in	  
	  (*	  Error.debug ("trying to open "^basic_file); *)
	  if Bfile.isBfile basic_file
	  then open_in basic_file
	  else		    (* File not found ...*)
	    raise (Invalid_argument ("File not found : "^filename))     
    in 
      (* Parsing of the found file *)
      begin
	try
	  Error.debug ("Parsing of "^ (Bfile.base_name filename)) ;
	  let lexbuf = Lexing.from_channel cin in
	  let res = Bparser.amn Blexer.token lexbuf in
	    begin
	      close_in cin;res
	    end
	with 
	    Blast.Parse_error(nb,errmsg) -> 
	      close_in cin;
	      raise (Invalid_argument ("retrieve_ast_from : parse error :"^errmsg))
	  |	_ -> close_in cin;
		  raise Parsing.Parse_error
      end
  with 
    | Sys_error s ->  
	raise (Sys_error s)
    | Parsing.Parse_error -> 
	raise (Invalid_argument "retrieve_ast_from : Parse error")


        
let eds_INVARIANT deltaP filename destdir=
  try 
    let mch_ast = retrieve_ast_from filename in
    let clause_list = Blast_acc.get_clause_list mch_ast in
    let invariant = Clause_acc.get_Invariant clause_list in
    Error.debug ("Generation des EDS Invariant");
    eds_generate "EDS Invariant" deltaP invariant filename destdir
  with
    _ -> Error.debug ("Pas d'EDS pour ce composant");
      raise No_po
	
