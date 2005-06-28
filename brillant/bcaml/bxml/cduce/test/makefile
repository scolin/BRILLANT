main :
	ocamlopt -I ../../ -I ../ -c main.ml

exec : 
	ocamlfind ocamlopt   -I ../../../messages -I ../../../blast -I ../../../xml -I ../../../bxml -I ../../../bxml/cduce/ -ccopt -L../../../messages -ccopt -L../../../blast -ccopt -L../../../xml -ccopt -L../../../bxml -ccopt -L../../../bxml/cduce/   libMessages.cmxa libXml.cmxa libBlast.cmxa libBxml.cmxa bxml2blast.cmxa -package cduce -linkpkg  -o exec main.cmx

clean : 
	rm *.cm* *.cdo *.a *.o exec

all : main exec