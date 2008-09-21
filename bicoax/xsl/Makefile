#!/usr/bin/make -f

LIBDIR = $(DESTDIR)/usr/share/brillant/bxml/xsl

LIBRARIES = bgop2bicoax

build:

install:
	mkdir -p $(LIBDIR)
	cp $(LIBRARIES:=.xsl) $(LIBDIR)

clean:
	rm -f Makefile~ $(LIBRARIES:=.xsl~)
