{
  open Cspparser;;
  let string_chars s = String.sub s 1 ((String.length s)-2) ;;
 }
 
 rule token = parse
     [' ' '\t' '\n']       { token lexbuf }
   | "--"   { line_comment lexbuf }
   | "{-"   { block_comment lexbuf}
   | ['0'-'9']+ as lxm { INT (int_of_string lxm) }
   | ['+' '-' '*' '/' '%' ]  { RELAT_2 (Lexing.lexeme lexbuf) }
   | ['<' '>' ]  { RELAT_2 (Lexing.lexeme lexbuf) }
   | "!="
   | "=="        { RELAT_2 (Lexing.lexeme lexbuf) }
   | "<="        { RELAT_2 (Lexing.lexeme lexbuf) }
   | ">="        { RELAT_2 (Lexing.lexeme lexbuf) }
   | '('  { LPARE }
   | ')'  { RPARE }
   | '.'  { POINT }
   | '?'  { QUEST }
   | '!'  { EXCLA }
   | '='  { EQUAL }   
   | '&'  { AND }
   | "->" { FOLLO }
   | "[]" { CHOIC }
   | '{'  { LBRAC }
   | '}'  { RBRAC }
   | '|'  { VERTI }
   | ','  { COMMA }
   | ':'  { COLON }
   | "[|" { LCHAN }
   | "|]" { RCHAN }
   | "\\" { SLASH }
   | "STOP" {STOP}
   | "SKIP" {SKIP}
   | '"' [^ '"']* '"'  { STR (string_chars (Lexing.lexeme lexbuf)) }
   | "include"         { INCLUDE }
   | "datatype"        { DATATYPE }
   | "nametype"        { NAMETYPE }
   | "channel"		     { CHANNEL }
   | "assert"	         { ASSERT }
   
   | "union"           { RELAT_2 (Lexing.lexeme lexbuf) }
   | "inter"           { RELAT_2 (Lexing.lexeme lexbuf) }
   | "diff"            { RELAT_2 (Lexing.lexeme lexbuf) }
   | "member"          { RELAT_2 (Lexing.lexeme lexbuf) }
   | "Union"         { RELAT_1 (Lexing.lexeme lexbuf) }
   | "Inter"         { RELAT_1 (Lexing.lexeme lexbuf) }
   | "card"          { RELAT_1 (Lexing.lexeme lexbuf) }
   | "empty"         { RELAT_1 (Lexing.lexeme lexbuf) }
   | "set"           { RELAT_1 (Lexing.lexeme lexbuf) }
   | "Set"           { RELAT_1 (Lexing.lexeme lexbuf) }
   | "Seq"           { RELAT_1 (Lexing.lexeme lexbuf) }
   
   | "not"           { RELAT_1 (Lexing.lexeme lexbuf) }
   | "OR" | "or" { RELAT_2 (Lexing.lexeme lexbuf) }
   | "AND"| "and"{ RELAT_2 (Lexing.lexeme lexbuf) }
   
   | ":[ deadlock free [F] ]"     { DEADLOCK_FREE }
   | ":[ divergence free ]"       { DIVERGENCE_FREE }
   | "[|" ['A'-'z' '0'-'9' ' ' ',']+ "|]" { GROUPE_CHANNEL }
   | "|||" | "|~|"                    { INTERLEAVING }
   | "@"               {LAMDA}
   | "TRUE" | "true"   { BOOL true }
   | "FALSE" | "false" { BOOL false }
   | "IF" | "if"       { IF }
   | "THEN" | "then"   { THEN }
   | "ELSE" | "else"   { ELSE }
   | "END"  | "end"    { END }
   | ['A'-'z''0'-'9']+ { IDENT (Lexing.lexeme lexbuf)}
   
   
   | _    {DIVER (Lexing.lexeme lexbuf)}
   | eof { EOF }
   
and block_comment = parse
    "-}"  { token lexbuf   }
  | eof   {Error.error "unterminated comment"}
  | _     { block_comment lexbuf }
  
and line_comment = parse
    '\n'  { token lexbuf   }
  | eof   { EOF}
  | _     { line_comment lexbuf }

