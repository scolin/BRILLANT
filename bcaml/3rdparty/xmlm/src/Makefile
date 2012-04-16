
SOURCES =
SOURCES += xmlm.ml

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

install:

include OCamlMakefile
