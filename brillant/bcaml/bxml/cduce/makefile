#!/usr/bin/make -f

# $Id$

# Dans BCaml
# BLASTDIR=../../blast/

# Dans Btyper
BLASTDIR=../../btyper/blast/


interface :
	ocamlc -I $(BLASTDIR) -c bxml2blast.mli

cducebin :
	cduce -I . --compile bxml2blast.cd

mlfile :
	/usr/bin/cduce -I $(BLASTDIR) --mlstub bxml2blast.cdo > bxml2blast.ml

camlbin :
	ocamlfind ocamlopt -I $(BLASTDIR) -c -package cduce bxml2blast.ml

camllib :
	ocamlopt -a bxml2blast.cmx -o bxml2blast.cmxa

clean : 
	rm *.cm* *.cdo *.a *.o *.cmi

all : interface cducebin mlfile camlbin camllib

.SUFFIXES: .cd .cdo

.cd: $<
	cduce -I . --compile $< 