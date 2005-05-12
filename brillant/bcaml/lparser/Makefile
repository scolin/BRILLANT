# $Id$

# Variables shared by the BCaml tools
# Setting default values for variables, allowing work in a single directory

TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES=
SOURCES+= bparser.mly 
SOURCES+= blexer.mll 
SOURCES+= debug.ml
SOURCES+= bfile.ml
SOURCES+= amn_cache.ml
SOURCES+= parser_lib.ml


############################################################################

YFLAGS = -v 

RESULT= libBparser

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"


INCDIRS = 
INCDIRS+= ../messages
INCDIRS+= ../blast

LIBDIRS = 
LIBDIRS+= ../messages
LIBDIRS+= ../blast 

LIBS = 
LIBS+= libMessages
LIBS+= libBlast

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
