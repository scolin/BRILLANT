# $Id$

# Setting default values for variables, allowing work in a single directory
TOPPATH=..
include $(TOPPATH)/make/Make.gen


SOURCES  =
SOURCES += lc.ml
SOURCES += pc.ml
SOURCES += pp.ml
SOURCES += xml.ml
SOURCES += xmlerror.ml
SOURCES += xmlstate.ml
SOURCES += xmlparse.mly
SOURCES += xmlscan.mll
SOURCES += ppxml.ml
SOURCES += std.ml

############################################################################

RESULT = libXml

all: $(ARCH)-code-library
	@echo " ========================================================"
	@echo " Library : OK for $(ARCH) $(RESULT)"	
	@echo " ========================================================"

############################################################################


include $(TOPPATH)/make/make.dotty
include $(TOPPATH)/make/OCamlMakefile
