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
#SOURCES+= depliage.ml
#SOURCES+= tree.ml
#SOURCES+= unfold_lib.ml
#SOURCES+= unfold.ml
#SOURCES+= unfold_analyse.ml
#SOURCES+= unfold_main.ml
SOURCES+= unfold_lib2.ml
SOURCES+= unfold2.ml

############################################################################

RESULT = libBunfold

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

LIBS = 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libXml
LIBS+= libBxml
LIBS+= libBparser
LIBS+= libBlib


LIBDIRS = 
LIBDIRS+= ../messages
LIBDIRS+= ../blast 
LIBDIRS+= ../xml 
LIBDIRS+= ../bxml 
LIBDIRS+= ../lparser
LIBDIRS+= ../lib

INCDIRS = 
INCDIRS+= ../messages
INCDIRS+= ../blast
INCDIRS+= ../xml
INCDIRS+= ../bxml 
INCDIRS+= ../lparser 
INCDIRS+= ../lib 

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
