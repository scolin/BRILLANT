# $Id$ 

# Setting default values for variables, allowing work in a single directory
BTYPERTOPPATH=..
TOPPATH=$(BTYPERTOPPATH)
include $(TOPPATH)/make/Make.gen
include $(TOPPATH)/Makefile.odoc


SOURCES =
SOURCES+= bparser.mly 
SOURCES+= blexer.mll

############################################################################

YFLAGS = -v

RESULT= libBtyperparser

TRASH=bparser.output


all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= $(BTYPERTOPPATH)/lib
INCDIRS+= $(BTYPERTOPPATH)/blast

LIBDIRS = 
LIBDIRS+= $(BTYPERTOPPATH)/lib
LIBDIRS+= $(BTYPERTOPPATH)/blast

LIBS = 
LIBS+= libBtyperlib
LIBS+= libBtyperblast



############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile

TRASH=bparser.output

