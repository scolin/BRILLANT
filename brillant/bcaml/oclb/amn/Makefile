#!/usr/bin/make -f
#$Id$

TOPDIR=..
OCAMLMAKEFILE=$(TOPDIR)/OCamlMakefile
OCDOCMAKEFILE=$(TOPDIR)/Make.gen

SOURCES=
SOURCES+=b.ml
SOURCES+=b2string.ml

ARCH=byte
RESULT=libAMN

all: $(ARCH)-code-library


include $(OCAMLMAKEFILE)
include $(OCDOCMAKEFILE)

# ocaml-tools debian package
#include /usr/share/ocaml-tools/OCamlMakefile

