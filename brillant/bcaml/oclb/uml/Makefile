#!/usr/bin/make -f

# $Id$

TOPDIR=..
OCAMLMAKEFILE=$(TOPDIR)/OCamlMakefile
OCDOCMAKEFILE=$(TOPDIR)/Make.gen

SOURCES=
SOURCES+=uml.ml
SOURCES+=pn_exemple.ml

RESULT=libUML

ARCH=byte


all: $(ARCH)-code-library


include $(OCAMLMAKEFILE)
include $(OCDOCMAKEFILE)

#include /usr/share/ocaml-tools/OCamlMakefile

