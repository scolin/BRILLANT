# $Id$

# Setting default values for variables, allowing work in a single directory

SOURCES =
SOURCES += src/xmlm.ml

############################################################################

RESULT = libXmlm

all: all-byte all-native

all-byte: bcl
	@echo " Library : OK for $(RESULT) (bytecode)"
	@echo " ========================================================"

all-native: ncl
	@echo " Library : OK for $(RESULT) (native code)"
	@echo " ========================================================"

############################################################################

install: # void target (GM)

#OCAMLMAKEFILE=OCamlMakefile
include OCamlMakefile
