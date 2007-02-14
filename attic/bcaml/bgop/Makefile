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
INCDIRS+= ../messages 
INCDIRS+= ../blast 
INCDIRS+= ../lparser 
INCDIRS+= ../xml
INCDIRS+= ../bxml
INCDIRS+= ../lib
INCDIRS+= ../lgop 

LIBDIRS = 
LIBDIRS+= ../messages 
LIBDIRS+= ../blast 
LIBDIRS+= ../lparser 
LIBDIRS+= ../xml
LIBDIRS+= ../bxml
LIBDIRS+= ../lib 
LIBDIRS+= ../lgop 

LIBS =
LIBS+= unix 
LIBS+= str 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libXml
LIBS+= libBxml
LIBS+= libBparser
LIBS+= libBlib
LIBS+= libBgop

############################################################################

include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
include ../Makefile.odoc
