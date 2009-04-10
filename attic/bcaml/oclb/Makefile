#!/usr/bin/make -f
# General Makefile

# $Id$

# mode silencieux
# ameliore la lisibilite des messages
MAKE = make -s


#-----------------------------------------------------------
DIRS =
DIRS+=ioXML
DIRS+=amn
DIRS+=ocl
DIRS+=uml
DIRS+=loclb
#DIRS+=gui
DIRS+=uml2b


0help:
	@echo "Targets				Builds"
	@echo "-------				------"
	@grep '^[a-z]*\:' Makefile

all: 				# Build all tools
	@for i in $(DIRS); do \
	echo "compiling	[$$i]" ;\
	$(MAKE) -C $$i TOPPATH=.. ARCH=byte all ;\
	$(MAKE) -C $$i TOPPATH=.. ARCH=native all ;\
	done

clean:				# Cleaning
	@for i in $(DIRS); do \
	echo "cleaning	[$$i]" ;\
	$(MAKE) -C $$i TOPPATH=.. ARCH=byte clean ;\
	$(MAKE) -C $$i TOPPATH=.. ARCH=native clean ;\
	done

veryclean: clean		# Cleaning and purging
	if [ -d bin ]; then cd bin && rm -rf */*; fi
	-find . -name "*.output" | xargs rm -rf
	-find . -name "*~" | xargs rm -rf
	-find . -name "#*#" | xargs rm -rf
# profiling files #---------------------------------
	-find . -name "*.cm*" | xargs rm -rf
# OcamlMakefile  dependencies files #---------------
	-find . -name "*._d" | xargs rm -rf
	-find . -name "._bcdi" | xargs rm -rf
	-find . -name "._ncdi" | xargs rm -rf

test:				# Testing examples
	make -f Make.B

