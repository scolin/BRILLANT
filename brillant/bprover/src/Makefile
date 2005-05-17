#######################################################
#                                                     #
#           Copyright 2004 Jérôme Rocheteau           #
#                                                     #
#   This file is distributed under the terms of the   #
#    GNU Lesser General Public License Version 2.1    #
#                                                     #
#######################################################

#!/usr/bin/make 

SRC = misc
SRC+= symb
SRC+= type
SRC+= term
SRC+= base
SRC+= scan
SRC+= mule
SRC+= main

BIN = bprover

BINDIR=$(DESTDIR)/usr/bin

all: build 

build: 
	ocamlopt -c misc.ml
	ocamlopt -c symb.ml
	ocamlopt -c type.ml
	ocamlopt -c term.ml
	ocamlopt -c base.ml
	ocamlopt -pp camlp4o -c scan.ml
	ocamlopt -c mule.ml
	ocamlopt -c main.ml
	ocamlopt -o $(BIN) $(SRC:=.cmx)

clean: 
	rm -f $(SRC:=.ml~) 
	rm -f $(SRC:=.mli) 
	rm -f $(SRC:=.cmi) 
	rm -f $(SRC:=.cmo) 
	rm -f $(SRC:=.cmx) 
	rm -f $(SRC:=.o) 
	rm -f Makefile~ $(BIN)

install: 
	mkdir -p $(BINDIR)
	cp $(BIN) $(BINDIR)

remove: 

archive: 
