SUBDIRS = lib

FILES = main.ml

EXTRADEPS = unix str
DEPS = Bcaml Bparser CSPB

BIN = cspb-cli
