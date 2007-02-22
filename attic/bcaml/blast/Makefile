# BLAST Makefile
#
# Copyright 2000 -- INRETS-ESTAS (contact georges.mariano@inrets.fr)
#
# This file is used to generate the Bparser binary
# $Id$

# Variables shared by the different BCaml tools
# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES+= affix.ml
SOURCES+= bbop.ml
SOURCES+= modules.ml
SOURCES+= blast.ml 
SOURCES+= blast_mk.ml
SOURCES+= id_acc.ml
SOURCES+= subst_acc.ml
SOURCES+= expr_acc.ml
SOURCES+= pred_acc.ml
SOURCES+= clause_acc.ml
SOURCES+= blast_acc.ml
SOURCES+= bscoping.ml

SOURCETEX = $(patsubst %.ml, %.ml.tex, $(SOURCES))

############################################################################

RESULT= libBlast

all: $(ARCH)-code-library AMN.rng
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS = 
INCDIRS+=$(TOPPATH)/messages

LIBS = 
LIBS+= str 

############################################################################

include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile

.SUFFIXES: .dtd .rng .xsd

.dtd.rng:
	trang  -I dtd  -O rng  $<  $@ 

.dtd.xsd:
	trang  -I dtd  -O xsd  $<  $@ 
