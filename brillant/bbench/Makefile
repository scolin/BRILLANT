#!/usr/bin/make -f

# $Id$

# BBench "installation" 
# (just for the building of debian corresponding package
# make install

DESTDIR=
BRILLANT=$(DESTDIR)/var/lib/brillant
BBENCHDIR=bbench

install:
	mkdir -p $(BRILLANT)/$(BBENCHDIR)/
	cp -R classic/ $(BRILLANT)/$(BBENCHDIR)/
	find $(BRILLANT)/$(BBENCHDIR)/ -name CVS | xargs rm -rf
