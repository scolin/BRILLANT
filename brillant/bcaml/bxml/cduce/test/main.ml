let file = Sys.argv.(1);; 
let machine = Bxml2blast.bxml2blast(file);;

(*print_string(Bxml.to_string(machine));;*)
Utils.print_amn (machine) ;
