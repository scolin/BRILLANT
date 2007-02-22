# $Id$

# Variables shared by the BCaml tools
# Setting default values for variables, allowing work in a single directory

TOPPATH=../..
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
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"


INCDIRS = 
INCDIRS+= $(TOPPATH)/messages
INCDIRS+= $(TOPPATH)/blast

LIBDIRS = 
LIBDIRS+= $(TOPPATH)/messages
LIBDIRS+= $(TOPPATH)/blast 

LIBS = 
LIBS+= libMessages
LIBS+= libBlast

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
