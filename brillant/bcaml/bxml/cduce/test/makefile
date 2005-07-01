exec : 
	ocamlfind ocamlopt   -I ../../../btyper/blast -I ../../../btyper/txt/ -I ../../../btyper/typing/ -I ../../../bxml/cduce/  -ccopt -L../../../btyper/blast -ccopt -L../../../btyper/txt -ccopt -L../../../btyper/typing -ccopt -L../../../bxml/cduce/ libBtyperblast.cmxa libBtypertxt.cmxa libBtypertyping.cmxa bxml2blast.cmxa -package cduce -linkpkg  -o exec main.ml

clean : 
	rm *.cm* *.cdo *.a *.o exec

all : exec