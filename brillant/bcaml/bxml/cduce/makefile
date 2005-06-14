interface :
	ocamlc -c bxml2blast.mli

cducebin :
	cduce -I . --compile bxml2blast.cd

camlbin :
	ocamlfind ocamlc -c -package cduce -pp "cdo2ml -static" -impl bxml2blast.cdo

clean : 
	rm *.cmo *.cmi *.cdo 

all : interface cducebin camlbin