

SOURCES=
SOURCES+=ocl2b.ml
#SOURCES+=ocl2bGui.ml

ARCH=byte
RESULT=ocl2b

all: $(ARCH)-code-library

INCDIRS =
INCDIRS+=../amn
INCDIRS+=../ocl
INCDIRS+=../uml
INCDIRS+= /usr/lib/ocaml/3.06/labltk/

LIBS=
LIBS+=libAMN
LIBS+=libOCL
LIBS+=libUML
LIBS+=labltk

LIBDIRS=
LIBDIRS+= $(INCDIRS)
LIBDIRS+= /usr/lib/ocaml/3.06/labltk/

include OCamlMakefile
