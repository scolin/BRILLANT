#!/usr/bin/make -f
# $Id$

LIBDIR = $(DESTDIR)/usr/share/brillant/bphox

PHX_FILES =
PHX_FILES += Bprop_def.phx 
PHX_FILES += Bprop_thm.phx
PHX_FILES += Bbool_def.phx
PHX_FILES += Bbool_thm.phx
PHX_FILES += Bprod_def.phx
PHX_FILES += Bprod_thm.phx
PHX_FILES += Bset_def.phx
PHX_FILES += Bset_thm.phx
PHX_FILES += Brel_def.phx
PHX_FILES += Brel_thm.phx
PHX_FILES += Bfun_def.phx
PHX_FILES += Bfun_thm.phx
PHX_FILES += Bseq_def.phx
PHX_FILES += Bseq_thm.phx
PHX_FILES += Bnum_def.phx
PHX_FILES += Bnum_thm.phx
PHX_FILES += Blib.phx

PHI_FILES= $(patsubst %.phx,%.phi,$(PHX_FILES))
PHO_FILES= $(patsubst %.phx,%.pho,$(PHX_FILES))

all: $(PHI_FILES)
	phox -c Blib.phx

install:
	mkdir -p $(LIBDIR)
	cp $(PHX_FILES) $(PHI_FILES) $(PHO_FILES) $(LIBDIR)

clean:
	rm -f *~ $(PHI_FILES) $(PHO_FILES)

.SUFFIXES :
.SUFFIXES : .phx .phi

.phx.phi:
	phox -c $< 
