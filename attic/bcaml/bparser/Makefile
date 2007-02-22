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
	@echo " Seems OK for $(RESULT)"
	@echo " ========================================================"


INCDIRS = 
INCDIRS+= $(TOPPATH)/messages
INCDIRS+= $(TOPPATH)/blast
INCDIRS+= $(TOPPATH)/xml
INCDIRS+= $(TOPPATH)/bxml
INCDIRS+= $(TOPPATH)/lib
INCDIRS+= lib

LIBDIRS = 
LIBDIRS+= $(TOPPATH)/messages 
LIBDIRS+= $(TOPPATH)/blast 
LIBDIRS+= $(TOPPATH)/xml
LIBDIRS+= $(TOPPATH)/bxml 
LIBDIRS+= $(TOPPATH)/lib 
LIBDIRS+= lib

LIBS =
LIBS+= unix 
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

