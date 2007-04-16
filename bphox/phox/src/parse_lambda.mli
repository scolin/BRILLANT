open Lambda
open Lexer

val get_def : string -> term

val add_def : string -> term -> unit

val parse_lambda : token Stream.t -> term

val output_all : unit -> unit

val output : string -> unit
