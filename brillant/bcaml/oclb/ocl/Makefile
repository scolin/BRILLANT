# $Id$

# OCL Abstract Syntax Library

TOPDIR=..
OCAMLMAKEFILE=$(TOPDIR)/OCamlMakefile
OCDOCMAKEFILE=$(TOPDIR)/Make.gen

SOURCES=
SOURCES+=oclParser.mly
SOURCES+=oclLexer.mll
SOURCES+=ocl.ml
SOURCES+=ocl2string.ml

ARCH=byte

RESULT=libOCL

all: $(ARCH)-code-library

include $(OCAMLMAKEFILE)
include $(OCDOCMAKEFILE)

#include /usr/share/ocaml-tools/OCamlMakefile

