# $Id$

DESTDIR=
PREFIX=$(DESTDIR)/usr
#PREFIX=./

bindir = $(PREFIX)/bin
srcdir = ./src
exec = studioB-linux

SHAREDIR=$(PREFIX)/share/brillant/studioB

CC = g++

comp:
	@ cd $(srcdir);	make; echo "Compilation done."

install: install-bin install-share

install-bin:
	@ if test -d $(bindir) ; then echo ; else mkdir $(bindir) ; fi ;
	@ if test -e $(srcdir)/$(exec) ; then echo ; else cd $(srcdir); make ; cd .. ; fi ;\
		cp $(srcdir)/$(exec) $(bindir)/ ; \
		echo "Installation done."

install-share:
	mkdir -p $(SHAREDIR)/icons
	cp icons/atelierb.gif icons/logob.bm icons/iconeb.bm $(SHAREDIR)/icons
	cp -R icons/iconsB $(SHAREDIR)/icons
	cp -R icons/icons_ed $(SHAREDIR)/icons
clean:
	@ cd $(srcdir); make clean; echo "Clean done."
