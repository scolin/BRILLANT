# $Id$

# Setting default values for variables, allowing work in a single directory
TOPPATH=../..
include $(TOPPATH)/make/Make.gen
include $(TOPPATH)/Makefile.odoc


SOURCES =
SOURCES+= page.ml 
SOURCES+= blast_page.ml 
SOURCES+= blast_txt.ml 
SOURCES+= pretty_txt.ml

############################################################################

RESULT = libBtypertxt

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= ../lib
INCDIRS+= ../blast
INCDIRS+= ../parser


LIBDIRS = 
LIBDIRS+= ../lib
LIBDIRS+= ../blast 
LIBDIRS+= ../parser 

LIBS = 
LIBS+= unix 
LIBS+= str 
LIBS+= libBtyperlib 
LIBS+= libBtyperblast 
LIBS+= libBtyperparser

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
