# LGOP Makefile
#
# Copyright 2000 -- INRETS-ESTAS (contact georges.mariano@inrets.fr)
#
# This file is used to generate the Bgop binary
# $Id$

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= po_adt.ml 
SOURCES+= po_acc.mli
SOURCES+= po_acc.ml
SOURCES+= gop_dc.mli 
SOURCES+= gop_dc.ml 
#SOURCES+= beds_lib.mli
#SOURCES+= beds_lib.ml  
SOURCES+= gop_lib.ml 

############################################################################

RESULT = libBgop

all: $(ARCH)-code-library
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"


LIBS = 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libBlib
LIBS+= libBparser


LIBDIRS = 
LIBDIRS+= ../messages
LIBDIRS+= ../blast 
LIBDIRS+= ../lparser 
LIBDIRS+= ../bxml 
LIBDIRS+= ../lib

INCDIRS = 
INCDIRS+= ../messages
INCDIRS+= ../blast
INCDIRS+= ../lparser 
INCDIRS+= ../bxml 
INCDIRS+= ../xml
INCDIRS+= ../lib 

############################################################################

include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
include $(TOPPATH)/Makefile.odoc

