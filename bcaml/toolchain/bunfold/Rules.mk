
SUBDIRS = lib

FILES = main2.ml

EXTRADEPS = unix str
DEPS = Xml Bcaml Bparser Gsl Bunfold

BIN = bunfold
