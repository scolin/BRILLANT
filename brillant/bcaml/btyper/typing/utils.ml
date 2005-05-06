(* $Id$ *)



let print_amn ast = 
  Blast_txt.page_txt Format.std_formatter (Blast_page.TXT.it_amn ast)

let print_substitution ast = 
  Blast_txt.page_txt Format.std_formatter (Blast_page.TXT.it_substitution ast)

let print_expr ast =
  Blast_txt.page_txt Format.std_formatter (Blast_page.TXT.it_expr ast)

let print_type_B ast =
  Blast_txt.page_txt Format.std_formatter (Blast_page.TXT.it_type_B ast)




