# $Id$

#
# Copyright 2000,2001,2002 -- INRETS-ESTAS (contact georges.mariano@inrets.fr)
#

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= bhll.ml
SOURCES+= blast.ml
SOURCES+= amn2bhll.ml
#DP enlever pour le moment SOURCES+= bhllxml.ml

#####################################################################

RESULT = libBHLL

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS = 
INCDIRS += $(TOPPATH)/blast
INCDIRS += $(TOPPATH)/messages
#INCDIRS += $(TOPPATH)/

LIBDIRS = 

LIBS =

#####################################################################

include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
