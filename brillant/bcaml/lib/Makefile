# $Id$

#
# Copyright 2000,2001,2002 -- INRETS-ESTAS (contact georges.mariano@inrets.fr)
#

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= id_handling.ml
SOURCES+= variables.ml
SOURCES+= instanciation.ml
SOURCES+= benv_basic.ml
SOURCES+= benv.ml
#SOURCES+= bgraph_old.ml
SOURCES+= bgraph.ml
SOURCES+= bgraph.mli
SOURCES+= project.ml
SOURCES+= gsl_adt.ml
SOURCES+= gsl_acc.ml
SOURCES+= gsl_lib.ml
SOURCES+= gsl_lib.mli
SOURCES+= gsl.ml
SOURCES+= gsl.mli


#####################################################################

RESULT = libBlib

all: $(ARCH)-code-library
#	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
#	@echo " ========================================================"

INCDIRS = 
INCDIRS+= ../messages
INCDIRS+= ../blast
INCDIRS+= ../bxml
INCDIRS+= ../lparser

LIBDIRS = 
LIBDIRS+= ../messages
LIBDIRS+= ../blast
LIBDIRS+= ../bxml
LIBDIRS+= ../lparser

LIBS =
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libBxml
LIBS+= libBparser

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
include $(TOPPATH)/Makefile.odoc
