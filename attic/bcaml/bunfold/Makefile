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
INCDIRS+= $(TOPPATH)/messages
INCDIRS+= $(TOPPATH)/blast 
INCDIRS+= $(TOPPATH)/xml
INCDIRS+= $(TOPPATH)/bxml
INCDIRS+= $(TOPPATH)/bparser/lib
INCDIRS+= $(TOPPATH)/lib
INCDIRS+= $(TOPPATH)/gsl
INCDIRS+= lib

LIBDIRS = 
LIBDIRS+= $(TOPPATH)/messages
LIBDIRS+= $(TOPPATH)/blast 
LIBDIRS+= $(TOPPATH)/xml
LIBDIRS+= $(TOPPATH)/bxml
LIBDIRS+= $(TOPPATH)/bparser/lib
LIBDIRS+= $(TOPPATH)/lib 
LIBDIRS+= $(TOPPATH)/gsl
LIBDIRS+= lib

LIBS =
LIBS+= unix 
LIBS+= str 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libXml
LIBS+= libBxml
LIBS+= libBparser
LIBS+= libBlib
LIBS+= libGsl
LIBS+= libBunfold

############################################################################


#include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
