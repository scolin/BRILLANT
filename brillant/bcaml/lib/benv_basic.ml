let basic = 
  ["ADD";"SUB";"BOOL";"TRUE";"FALSE";"MUL";"DIV";"STRING_WRITE";"STRING";"INT_WRITE"]
    
let find str =
  List.mem str basic
;;
