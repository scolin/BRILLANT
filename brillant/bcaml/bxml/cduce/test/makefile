interface :
	ocamlc -c bxml2blast.mli

cducebin :
	cduce -I . --compile bxml2blast.cd

camlbin :
	ocamlfind ocamlc -c -package cduce -pp "cdo2ml -static" -impl bxml2blast.cdo

main :
	ocamlc -c main.ml

exec :
	ocamlfind ocamlc -o exec -package cduce -linkpkg bxml2blast.cmo main.cmo

clean : 
	rm *.cmo *.cmi *.cdo exec

all : interface cducebin camlbin main exec
	./exec