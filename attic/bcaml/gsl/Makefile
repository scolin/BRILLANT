# LGSL Makefile
#
# Copyright 2000 -- INRETS-ESTAS (contact georges.mariano@inrets.fr)
#
# This file is used to generate the Bgop binary
# $Id: Makefile 536 2007-02-22 14:09:44Z scolin $

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= gsl_adt.ml
SOURCES+= gsl_acc.ml
SOURCES+= gsl_lib.ml
SOURCES+= gsl_lib.mli
SOURCES+= gsl.ml
SOURCES+= gsl.mli

############################################################################

RESULT = libGsl

all: $(ARCH)-code-library
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"


LIBS = 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libBlib


LIBDIRS = 
LIBDIRS+= $(TOPPATH)/messages
LIBDIRS+= $(TOPPATH)/blast 
#LIBDIRS+= $(TOPPATH)/bxml 
LIBDIRS+= $(TOPPATH)/lib

INCDIRS = 
INCDIRS+= $(TOPPATH)/messages
INCDIRS+= $(TOPPATH)/blast
#INCDIRS+= $(TOPPATH)/bxml 
INCDIRS+= $(TOPPATH)/xml
INCDIRS+= $(TOPPATH)/lib 

############################################################################

include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
include $(TOPPATH)/Makefile.odoc

