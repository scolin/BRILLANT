# $Id$

# Setting default values for variables, allowing work in a single directory

ARCH= native

SOURCES =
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
