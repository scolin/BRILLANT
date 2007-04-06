# $Id$ 

# Setting default values for variables, allowing work in a single directory
BTYPERTOPPATH=..
TOPPATH=$(BTYPERTOPPATH)
include $(TOPPATH)/make/Make.gen



SOURCES = 
SOURCES+= except.ml
SOURCES+= id.mli
SOURCES+= id.ml
SOURCES+= tyenv.mli
SOURCES+= tyenv.ml 
SOURCES+= lecteur.ml
SOURCES+= utils.ml
SOURCES+= typing.mli 
SOURCES+= typing.ml 
SOURCES+= typer.ml 
#SOURCES+= ty2expr.ml

############################################################################

RESULT= libBtypertyping

all:  $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= $(BTYPERTOPPATH)/lib
INCDIRS+= $(BTYPERTOPPATH)/blast
INCDIRS+= $(BTYPERTOPPATH)/parser
INCDIRS+= $(BTYPERTOPPATH)/txt

LIBDIRS = 
LIBDIRS+= $(BTYPERTOPPATH)/lib
LIBDIRS+= $(BTYPERTOPPATH)/blast 
LIBDIRS+= $(BTYPERTOPPATH)/parser 
LIBDIRS+= $(BTYPERTOPPATH)/txt

LIBS = 
LIBS+= unix 
LIBS+= str 
LIBS+= libBtyperlib 
LIBS+= libBtyperblast 
LIBS+= libBtyperparser
LIBS+= libBtypertxt


############################################################################

include $(TOPPATH)/make/OCamlMakefile

include $(TOPPATH)/make/make.dotty


include $(TOPPATH)/Makefile.odoc