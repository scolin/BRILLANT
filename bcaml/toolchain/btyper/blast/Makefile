# $Id$


# Setting default values for variables, allowing work in a single directory
BTYPERTOPPATH=..
TOPPATH=$(BTYPERTOPPATH)
include $(TOPPATH)/make/Make.gen

include ../Makefile.odoc



SOURCES = 
SOURCES+= bbop.ml 
SOURCES+= blast.ml 
SOURCES+= blast_lib.ml 
SOURCES+= bbop_free.ml 
SOURCES+= blast_it.ml 
SOURCES+= blast_itself.ml
SOURCES+= blast_maps.ml
SOURCES+= options.ml

############################################################################

RESULT= libBtyperblast

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= $(BTYPERTOPPATH)/lib

LIBDIRS = 
LIBDIRS+= $(BTYPERTOPPATH)/lib

LIBS =
LIBS+= libBtyperlib


############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
