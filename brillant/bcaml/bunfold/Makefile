# BGOP Makefile
#
# Copyright 2000 -- INRETS-ESTAS (contact georges.mariano@inrets.fr)
#
# This file is used to generate the Bgop binary
# $Id$

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= main2.ml

############################################################################

RESULT = $(UNFOLDEXEC) 

all: $(ARCH)-code
	@echo " ========================================================"
	@echo " Seems OK for $(RESULT)"
	@echo " ========================================================"


INCDIRS = 
INCDIRS+= ../messages
INCDIRS+= ../blast 
INCDIRS+= ../xml
INCDIRS+= ../bxml
INCDIRS+= ../lparser 
INCDIRS+= ../lib
INCDIRS+= ../lunfold

LIBDIRS = 
LIBDIRS+= ../messages
LIBDIRS+= ../blast 
LIBDIRS+= ../xml
LIBDIRS+= ../bxml
LIBDIRS+= ../lparser 
LIBDIRS+= ../lib 
LIBDIRS+= ../lunfold

LIBS =
LIBS+= unix 
LIBS+= str 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libXml
LIBS+= libBxml
LIBS+= libBparser
LIBS+= libBlib
LIBS+= libBunfold

############################################################################


#include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
