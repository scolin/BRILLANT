# $Id$

# Makefile général pour le Btyper (IRIT)

# INVARIANT 0 #
# Dans le répertoire bcaml/
# La commande 'make all' (sans option) doit être autonome
# i.e. son utilisation avec paramétrage est facultative

# INVARIANT 1 #
# Dans le répertoire btyper/
# La commande 'make all' (sans option) doit être autonome
# i.e. son utilisation avec paramétrage est facultative


TOPPATH = ../..

#include $(TOPPATH)/make/Make.gen
include $(TOPPATH)/make/Makefile.conf

REALLY_QUIET=y
export REALLY_QUIET

# Silent make command
MAKE=make 

DIRS += lib
DIRS += blast
DIRS += parser
DIRS += txt
DIRS += typing
DIRS += tools

all: all-byte all-native

all-byte: byte

all-native: native

nc: native

byte:
	@for i in $(DIRS); do \
	($(MAKE) -C $$i  ARCH=byte all ;\
	) || break ;\
	done

native:
	@for i in $(DIRS); do \
	($(MAKE) -C $$i  ARCH=native all ;\
	) || break ;\
	done

doc: ocamldoc

ocamldoc:
	-for i in $(DIRS); do \
	($(MAKE) -C $$i  ocamldoc ;\
	) || break ;\
	done

install: install-native

install-byte:
	$(INSTALL) tools/btyper-byte $(bindir)/btyper

install-native:
	$(INSTALL) tools/btyper-native $(bindir)/btyper

clean: typ-clean
	for i in $(DIRS); do \
	($(MAKE) -C $$i  clean ;\
	) || break ;\
	done

typ-clean:
	-@rm -f *.ty* *.env


# Last line...

