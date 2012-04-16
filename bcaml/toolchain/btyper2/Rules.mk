SUBDIRS = lib

FILES = main.ml

EXTRADEPS = unix str
DEPS = Xml Bcaml Bparser Btyping

BIN = btyper2
