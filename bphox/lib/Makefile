#!/usr/bin/make -f
# $Id$

LIBDIR = $(DESTDIR)/usr/share/brillant/bphox

FILES = Bprop_def 
FILES+= Bprop_thm
FILES+= Bbool_def
FILES+= Bbool_thm
FILES+= Bprod_def
FILES+= Bprod_thm
FILES+= Bset_def
FILES+= Bset_thm
FILES+= Brel_def
FILES+= Brel_thm
FILES+= Bfun_def
FILES+= Bfun_thm
FILES+= Bseq_def
FILES+= Bseq_thm
FILES+= Bnum_def
FILES+= Bnum_thm
FILES+= Blib

PHOX=phox

all: build Blib.pho

build: $(FILES:=.phi)
#	$(PHOX) -c Blib.phx

install: $(FILES:=.phi) $(FILES:=.pho)
	mkdir -p $(LIBDIR)
	cp $(FILES:=.phx) $(FILES:=.pho) $(FILES:=.phi) $(LIBDIR)

clean:
	rm -f Makefile~ $(FILES:=.phx~) $(FILES:=.pho) $(FILES:=.phi)

.SUFFIXES :
.SUFFIXES : .phx .phi .pho

.phx.phi:
	$(PHOX) -c $< 

.phx.pho:
	$(PHOX) -c $<
