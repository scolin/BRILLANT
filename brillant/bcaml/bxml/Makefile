# Copyright 2000,2001 -- INRETS-ESTAS 
# (contact georges.mariano@inrets.fr)
# $Id$
#
# Copyright 2000,2001,2002,2003 INRETS-ESTAS (contact georges.mariano@inrets.fr)
#

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =	
SOURCES+= bxml.ml 

############################################################################

RESULT = libBxml

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

INCDIRS =  
INCDIRS+= ../messages
INCDIRS+= ../blast
INCDIRS+= ../xml

LIBS =
LIBS+= unix 
LIBS+= str 
LIBS+= libXml
LIBS+= libBlast

LIBDIRS = 
LIBDIRS+= ../messages
LIBDIRS+= ../blast
LIBDIRS+= ../xml 

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
