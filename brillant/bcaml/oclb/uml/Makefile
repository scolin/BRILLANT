#!/usr/bin/make -f

# $Id$



IOXMLDIR=../ioXML



all:
	ocamlc -I $(IOXMLDIR) -pp "camlp4o $(IOXMLDIR)/pa_ioXML.cmo" -c uml.mli
	ocamlc -I $(IOXMLDIR) -pp "camlp4o $(IOXMLDIR)/pa_ioXML.cmo" -c uml.ml

	ocamlc uml.cmo -a -o libUML.cma pn_exemple.mli pn_exemple.ml


clean:
	-rm -f *.cm?

