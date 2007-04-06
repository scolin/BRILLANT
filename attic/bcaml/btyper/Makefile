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


TOPPATH = .

include $(TOPPATH)/make/Make.gen

REALLY_QUIET=y
export REALLY_QUIET

# Silent make command
MAKE=make -s

DIRS += lib
DIRS += blast
DIRS += parser
DIRS += txt
DIRS += typing
DIRS += tools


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

all: byte native


clean: typ-clean
	@for i in $(DIRS); do \
	($(MAKE) -C $$i TOPPATH=../$(TOPPATH) ARCH=$(ARCH) clean ;\
	) || break ;\
	done

typ-clean:
	-@rm -f *.ty* *.env

# MG test rapide -- pas beau...

TEST = /usr/share/doc/bcaml/examples/BOILER/spec/
TYPER = ./tools/$(TYPEREXEC)

MCHS = $(wildcard $(TEST)/*.mch)

localtest:
	cp $(TYPER) /usr/local/bin/btyper

tunit:
	for m in $(MCHS); do\
	$(TYPER) $$m;\
	done

# Last line...

