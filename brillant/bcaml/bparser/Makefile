# $Id$

# Variables shared by the different Bcaml tools
# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES =
SOURCES+=	main.ml

############################################################################

RESULT= $(PARSEREXEC)

all: $(ARCH)-code
	@echo " ========================================================"
	@echo " Seems OK for $(RESULT)"
	@echo " ========================================================"


INCDIRS = 
INCDIRS+= ../messages
INCDIRS+= ../blast
INCDIRS+= ../xml
INCDIRS+= ../bxml
INCDIRS+= ../lib
INCDIRS+= ../lparser

LIBDIRS = 
LIBDIRS+= ../messages 
LIBDIRS+= ../blast 
LIBDIRS+= ../xml
LIBDIRS+= ../bxml 
LIBDIRS+= ../lib 
LIBDIRS+= ../lparser

LIBS = unix 
LIBS+= str 
LIBS+= libMessages
LIBS+= libBlast
LIBS+= libXml 
LIBS+= libBxml 
LIBS+= libBlib
LIBS+= libBparser

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile

