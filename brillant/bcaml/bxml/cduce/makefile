interface :
	ocamlc -I ../../btyper/blast/ -c bxml2blast.mli

cducebin :
	cduce -I . --compile bxml2blast.cd

mlfile :
	/usr/bin/cduce -I ../../btyper/blast/ --mlstub bxml2blast.cdo > bxml2blast.ml

camlbin :
	ocamlfind ocamlopt -I ../../btyper/blast/ -c -package cduce bxml2blast.ml

camllib :
	ocamlopt -a bxml2blast.cmx -o bxml2blast.cmxa

clean : 
	rm *.cm* *.cdo *.a *.o

all : interface cducebin mlfile camlbin camllib