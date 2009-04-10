#!/usr/bin/make -f

# $Id$

TOPDIR=..


IOXMLDIR=$(TOPDIR)/ioXML
IOXMLOPTIONS=-I $(IOXMLDIR) -pp "camlp5o $(IOXMLDIR)/pa_ioXML.cmo" -c



all:
	#production de la bibliothèque objet libUML.cma (code-octet)
	ocamlc $(IOXMLOPTIONS) uml.mli
	ocamlc $(IOXMLOPTIONS) uml.ml
	ocamlc uml.cmo -a -o libUML.cma pn_exemple.mli pn_exemple.ml


	#production de la bibliothèque objet libUML.cmxa (natif)
	ocamlopt $(IOXMLOPTIONS) uml.mli
	ocamlopt $(IOXMLOPTIONS) uml.ml
	ocamlopt uml.cmx -a -o libUML.cmxa pn_exemple.mli pn_exemple.ml


clean:
	-rm -f *.cm* *.a *.o

