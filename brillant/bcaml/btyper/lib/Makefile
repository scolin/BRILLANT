# $Id$ 

# Setting default values for variables, allowing work in a single directory
TOPPATH=../..
include $(TOPPATH)/make/Make.gen


SOURCES =
SOURCES+=  utils.ml 
SOURCES+=  error.ml 
SOURCES+=  linenum.mll 
SOURCES+=  location.ml 
SOURCES+=  entete.ml

############################################################################

RESULT = libBtyperlib

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
include $(TOPPATH)/Makefile.odoc

