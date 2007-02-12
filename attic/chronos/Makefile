#!/usr/bin/make -f

MAKE = make -s --no-print-directory

NAME = chronos
VERSION = 0.1

RPMSOURCES = ~/pkg/rpm/SOURCES

build: 
	cd src ; $(MAKE) build
	cd man ; $(MAKE) build

install:
	cd src ; $(MAKE)  install
	cd man ; $(MAKE)  install

clean:
	cd src ; make clean
	cd man ; make clean
	rm -f Makefile~ src/Makefile~

archive: clean
	cd .. ; tar zcvf $(NAME)-$(VERSION).tar.gz $(notdir $(shell pwd))
	cd .. ; tar jcvf $(NAME)-$(VERSION).tar.bz2 $(notdir $(shell pwd))

package: archive
	dpkg-buildpackage -rfakeroot
	fakeroot debian/rules clean
	mv ../$(NAME)-$(VERSION).tar.bz2 $(RPMSOURCES)
	mv ../$(NAME)-$(VERSION).tar.gz $(RPMSOURCES)
	rpm -ba rpm/chronos.spec
