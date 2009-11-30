  (**
   * nhnghia
   * tous les types de donnes de CSP
   *)
type csp = 
      Include of string
    | Definition of definition
    | Process of process
and definition = 
      Datatype of datatype
    | Nametype of nametype
    | Constant of constant
    | Channel  of channel
    | GroupeChannel of string * (string list)
and datatype = string * (string list)
and nametype = string * expr
and constant = string * expr
and channel = string * expr list
and groupe_channel = string * (string list)
and process = string * (string list) * (process_body list)

and process_body = 
      BodyParen of (process_body list)
    | ChannelCall of string * (channel_param list)
    | ProcessCall of string * (expr list)
    | Choice of ((process_body list) list)
    | If of expr * (process_body list) * (process_body  list)
    | Lambda of string * expr * (process_body list)
    | Funx of string
    
and channel_param = 
      channel_param_type * expr    
      
and channel_param_type = IN | OUT | ID
and expr =
      ExprParen of expr 
    | String of string
    | Int of int
    | Bool of bool
    | Set of set
    | ExprBin1 of string * expr * expr
    | ExprBin2 of expr * string * expr
    | ExprUn of string * expr
and set = 
      SetName of string
    | SetEnum of expr list
    | SetBound of expr * expr

 ;;
