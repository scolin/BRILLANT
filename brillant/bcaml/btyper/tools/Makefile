# $Id$ 

# Setting default values for variables, allowing work in a single directory
TOPPATH=../..
include $(TOPPATH)/make/Make.gen


SOURCES =       
SOURCES+= tools.ml 

############################################################################

RESULT = $(TYPEREXEC)

all: $(ARCH)-code
	@echo " ========================================================"
	@echo " Seems OK for $(RESULT)"
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= ../lib
INCDIRS+= ../blast
INCDIRS+= ../parser
INCDIRS+= ../txt
INCDIRS+= ../typing 

LIBDIRS = 
LIBDIRS+= ../lib
LIBDIRS+= ../blast 
LIBDIRS+= ../parser 
LIBDIRS+= ../txt
LIBDIRS+= ../typing 

LIBS = 
LIBS+= unix 
LIBS+= str 
LIBS+= libBtyperlib 
LIBS+= libBtyperblast 
LIBS+= libBtyperparser
LIBS+= libBtypertxt
LIBS+= libBtypertyping
 

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile

include $(TOPPATH)/Makefile.odoc

