#!/usr/bin/make -f

# $Id$



TOPDIR=..
OCAMLMAKEFILE=$(TOPDIR)/OCamlMakefile

SOURCES=
SOURCES+=uml2b.ml

ARCH=byte
RESULT=uml2b

all: $(ARCH)-code


INCDIRS =
INCDIRS+=../ioXML
INCDIRS+=../amn
INCDIRS+=../ocl
INCDIRS+=../uml
INCDIRS+=../loclb

LIBS=
LIBS+=libAMN
LIBS+=libOCL
LIBS+=libUML
LIBS+=ocl2b

OCAMLBLDFLAGS=ioXML.cmo

LIBDIRS=
LIBDIRS+= $(INCDIRS)


include $(OCAMLMAKEFILE)
