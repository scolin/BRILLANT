# $Id$

OCAMLC   = ocamlc
CAMLP4   = camlp4r
OCAMLOPT = ocamlopt
OCAMLDEP = ocamldep
LIBDIR = `ocamlc -where`

OBJS=pa_ioXML.cmo ioXML.cmo ioXML.cmi
OBJS_OPT=ioXML.cmx ioXML.o

byte: $(OBJS)
all: byte opt
opt: $(OBJS_OPT)

clean:
	rm -f *.cm[oix] *.o

depend:
	$(OCAMLDEP) -pp $(CAMLP4) *.ml* > .depend

install:
	cp -f $(OBJS) ioXML.mli $(LIBDIR)/camlp4
	if test -f ioXML.cmx ; then cp -f $(OBJS_OPT) $(LIBDIR)/camlp4/.; fi

rminstall:
	cd $(LIBDIR)/camlp4; rm $(OBJS) ioXML.mli; rm -f $(OBJS_OPT)

pa_ioXML.cmo: pa_ioXML.ml
	@if test `basename $<` != $<; then echo "Bad directory"; exit 1; fi
	$(OCAMLC) -pp $(CAMLP4) -I +camlp4 -c $<

.SUFFIXES: .mli .ml .cmi .cmo .cmx

.mli.cmi:
	@if test `basename $<` != $<; then echo "Bad directory"; exit 1; fi
	$(OCAMLC) -pp $(CAMLP4) -c $<

.ml.cmo:
	@if test `basename $<` != $<; then echo "Bad directory"; exit 1; fi
	$(OCAMLC) -pp $(CAMLP4) -c $<

.ml.cmx:
	@if test `basename $<` != $<; then echo "Bad directory"; exit 1; fi
	$(OCAMLOPT) -pp $(CAMLP4) -c $<

include .depend
