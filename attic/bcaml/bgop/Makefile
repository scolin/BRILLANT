# BGOP Makefile
#
# Copyright INRETS-ESTAS (contact georges.mariano@inrets.fr)
#
# This file is used to generate the Bgop binary
# $Id$

# Setting default values for variables, allowing work in a single directory
TOPPATH=..

include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= gop_mch.mli
SOURCES+= gop_mch.ml 
SOURCES+= gop_ref.mli 
SOURCES+= gop_ref.ml 
SOURCES+= gop_imp.mli
SOURCES+= gop_imp.ml
#SOURCES+= beds.mli
#SOURCES+= beds.ml
SOURCES+= gop.mli
SOURCES+= gop.ml
SOURCES+= gop_main.mli
SOURCES+= gop_main.ml

############################################################################

RESULT = $(GOPEXEC) 

all: $(ARCH)-code
	@echo " Seems OK for $(RESULT)"
	@echo " ========================================================"


INCDIRS = 
INCDIRS+= $(TOPPATH)/messages 
INCDIRS+= $(TOPPATH)/blast 
INCDIRS+= $(TOPPATH)/bparser/lib
INCDIRS+= $(TOPPATH)/xml
INCDIRS+= $(TOPPATH)/bxml
INCDIRS+= $(TOPPATH)/lib
INCDIRS+= $(TOPPATH)/gsl
INCDIRS+= lib

LIBDIRS = 
LIBDIRS+= $(TOPPATH)/messages 
LIBDIRS+= $(TOPPATH)/blast 
LIBDIRS+= $(TOPPATH)/bparser/lib
LIBDIRS+= $(TOPPATH)/xml
LIBDIRS+= $(TOPPATH)/bxml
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
LIBS+= libBgop

############################################################################

include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
include $(TOPPATH)/Makefile.odoc
