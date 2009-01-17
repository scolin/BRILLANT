#include ../config/Makefile.config

SOURCES =  pty_imp.ml buffer_imp.ml spawn_imp.ml expect_imp.ml expect_lib.ml pty.c
RESULT  = expect

CFLAGS = -I /usr/lib/ocaml/3.10.2/caml/

all: byte-code-library native-code-library
#all: profiling-byte-code-library profiling-native-code-library

OCAMLMAKEFILE=OCamlMakefile
include OCamlMakefile

