# $Id$ 

# Setting default values for variables, allowing work in a single directory
TOPPATH=../..
include $(TOPPATH)/make/Make.gen
include $(TOPPATH)/Makefile.odoc


SOURCES =
SOURCES+= bparser.mly 
SOURCES+= blexer.mll

############################################################################

YFLAGS = -v

RESULT= libBtyperparser

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= ../lib
INCDIRS+= ../blast

LIBDIRS = 
LIBDIRS+= ../lib
LIBDIRS+= ../blast

LIBS = 
LIBS+= libBtyperlib
LIBS+= libBtyperblast



############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
