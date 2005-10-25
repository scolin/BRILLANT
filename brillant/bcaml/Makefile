# BCaml General Makefile
# 
# Copyright 2000 INRETS-ESTAS 
# contact mailto:georges.mariano@inrets.fr 
# $Id$

#The path towards files defining common variables

TOPPATH=$(CURDIR)

include $(TOPPATH)/make/Make.gen



#Installation paths
DIST=
PREFIX=/usr/local
BINDIR = $(DIST)$(PREFIX)/bin
ETCDIR = $(DIST)/etc
SHAREDIR = $(DIST)$(PREFIX)/share/brillant/

DESTDIR=../BCaml-files

ARCHIVE = bcaml_$(VERSION)_src.tar
COMPRESS = gzip --force 
COMPARCHIVE=$(ARCHIVE).gz


# mode silencieux
# ameliore la lisibilite des messages
MAKE = make 


#-----------------------------------------------------------
DIRS =
DIRS+=messages 
DIRS+=blast 	
DIRS+=xml
DIRS+=bxml
DIRS+=lparser
DIRS+=lib
DIRS+=bparser
#DIRS+=btyper
DIRS+=lgop 
#
DIRS+=bgop
#DIRS+=lunfold
#DIRS+=bunfold

#DIRS+=bphox

#SC: 
#MG DIRS+=bhll

#		# la conversion UML->B
#MG#DIRS+=umlb 
#		# expérimentation graphique Tk/Gtk
#MG#DIRS+=gui 

#-----------------------------------------------------------


0help:
	@echo "Targets				Builds"
	@echo "-------				------"
	@grep '^[a-z]*\:' Makefile



byte:
	-@for i in $(DIRS); do \
	($(MAKE) -C $$i TOPPATH=.. ARCH=byte all);\
	done

ocamldoc:			# OCamlDoc'umentation -- Building
	-@for i in $(DIRS); do \
	echo "OCamldoc in $$i" ;\
	($(MAKE) -C $$i TOPPATH=.. ocamldoc);\
	done

WEB="../../../brillant-web"

pub:				# OCamlDoc'umentation -- Publishing
	-for i in $(DIRS); do \
	echo "Publishing ocamldoc  $$i" ;\
	mkdir -p $(WEB)/brillant/odoc/$$i/ ;\
	cp $$i/odoc/* $(WEB)/brillant/odoc/$$i/ ;\
	done

native:
	-@for i in $(DIRS); do \
	($(MAKE) -C $$i TOPPATH=.. ARCH=native all);\
	done

all: byte native
	 # Build all tools
	-cp bparser/$(PARSEREXEC) bin/bparser
	-cp bgop/$(GOPEXEC) bin/bgop
#	-cp btyper/tools/$(TYPEREXEC) bin/btyper

install: 0install		# Installation

0install: 0install-bin 0install-share

0install-bin:
	-cp bin/bparser $(BINDIR)/$(PARSERNAME)
	-cp bin/bgop $(BINDIR)/$(GOPNAME)
	-cp bin/btyper $(BINDIR)/$(TYPERNAME)
	-cp bin/brillant $(BINDIR)/
	-cp bin/boulinette $(BINDIR)/
	-cp bin/bxml2b $(BINDIR)/
	-cp bin/bxml2tex $(BINDIR)/

0install-share:
	-cp bin/brillant.conf $(ETCDIR)
	-mkdir -p $(SHAREDIR)/bxml/xsl
	-cp -p COPYRIGHT $(SHAREDIR)
	-cp -p README $(SHAREDIR)
	-cp -p  bxml/xsl/*.xsl $(SHAREDIR)/bxml/xsl/
	-cp -p  bxml/xsl/Makefile.* $(SHAREDIR)/bxml/xsl/
	-cp -p  bxml/xsl/README.* $(SHAREDIR)/bxml/xsl/
	-cp -p  bxml/xsl/*.sty $(SHAREDIR)/bxml/xsl/
	-cp -p  bxml/xsl/*.tex $(SHAREDIR)/bxml/xsl/
	mkdir -p $(SHAREDIR)/blast/
	-cp -p  blast/*.dtd $(SHAREDIR)/blast

packages:  0deb  		# Build Linux packages

0deb:				#	Debian package
	fakeroot ./debian/rules binary
	find debian/tmp -ls

0rpm: 0deb			#	Red-Hat package
	cd .. && fakeroot alien -r bcaml_*.deb 


archive: veryclean
	cd .. && tar\
	--exclude-from $(notdir $(CURDIR))/archive.exclude -cvf  $(ARCHIVE) \
	$(notdir $(CURDIR)) ;
	ls -l ../$(ARCHIVE)
	$(COMPRESS) ../$(ARCHIVE)

distrib: packages archive 
	mkdir -p $(DESTDIR)
	-cp ../$(ARCHIVE).gz $(DESTDIR)
	# copying Debian packages
	-cp ../bcaml_*.deb $(DESTDIR)
	# copying RedHat packages
	-cp ../bcaml-*.rpm $(DESTDIR)


clean:				# Cleaning
	@for i in $(DIRS); do\
	(echo "cleaning	[$$i]" ;\
	$(MAKE) -C $$i TOPPATH=.. ARCH=byte clean ;\
	$(MAKE) -C $$i TOPPATH=.. ARCH=native clean) ;\
	done


veryclean: clean		# Cleaning and purging
	cd bin && rm -rf */*
	-find . -name "*.output" | xargs rm -rf
	-find . -name "*~" | xargs rm -rf
	-find . -name "#*#" | xargs rm -rf
# profiling files #---------------------------------
	-find . -name "*.cm*" | xargs rm -rf
# OcamlMakefile  dependencies files #---------------
	-find . -name "*._d" | xargs rm -rf
	-find . -name "._d" | xargs rm -rf
	-find . -name "._bcdi" | xargs rm -rf
	-find . -name "._ncdi" | xargs rm -rf
	-find . -name "semantic.cache" | xargs rm -rf
	-rm -rf debian/tmp
	-rm -rf tools/dtd2html


.PHONY: docs

#include $(TOPPATH)/Makefile.odoc 