# $Id$ 

# Setting default values for variables, allowing work in a single directory
BTYPERTOPPATH=..
TOPPATH=$(BTYPERTOPPATH)

include $(TOPPATH)/make/Make.gen

TAG=$(ARCH)

SOURCES =       
SOURCES+= tools.ml 

############################################################################

RESULT = $(TYPEREXEC)

all: native-code byte-code
	@echo " ========================================================"
	@echo " Seems OK for $(RESULT)"
	@echo " ========================================================"

INCDIRS = 
INCDIRS+= $(BTYPERTOPPATH)/lib
INCDIRS+= $(BTYPERTOPPATH)/blast
INCDIRS+= $(BTYPERTOPPATH)/parser
INCDIRS+= $(BTYPERTOPPATH)/txt
INCDIRS+= $(BTYPERTOPPATH)/typing 

LIBDIRS = 
LIBDIRS+= $(BTYPERTOPPATH)/lib
LIBDIRS+= $(BTYPERTOPPATH)/blast 
LIBDIRS+= $(BTYPERTOPPATH)/parser 
LIBDIRS+= $(BTYPERTOPPATH)/txt
LIBDIRS+= $(BTYPERTOPPATH)/typing 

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

