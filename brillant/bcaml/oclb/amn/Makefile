#!/usr/bin/make -f
#$Id$

TOPDIR=..
OCAMLMAKEFILE=$(TOPDIR)/OCamlMakefile

SOURCES=
SOURCES+=amn.ml
SOURCES+=abs_b_conc.ml

ARCH=byte
RESULT=libAMN

all: $(ARCH)-code-library


include $(OCAMLMAKEFILE)

# ocaml-tools debian package
#include /usr/share/ocaml-tools/OCamlMakefile
