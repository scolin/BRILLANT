#!/usr/bin/make -f

MAKE = make -s --no-print-directory

NAME = brillant-bphox
VERSION = 0.1

RPMSOURCES = ~/pkg/rpm/SOURCES

help: 
	@echo "make build : Build the librairies of B/PhoX"
	@echo "make install : Install B/PhoX on GNU/Linux"
	@echo "make archive : Create Gunzipped and Bunzipped Tar archives"
	@echo "make package : Create Debian and RedHat packages"
	@echo "make help : Display this help message"

build: 
	cd bin ; $(MAKE) build
	cd xsl ; $(MAKE) build
	cd lib ; $(MAKE) build

install:
	cd bin ; $(MAKE)  install
	cd xsl ; $(MAKE)  install
	cd lib ; $(MAKE)  install 

clean:
	cd bin ; make clean
	cd xsl ; make clean
	cd lib ; make clean
	rm -f Makefile~

archive: clean
	cd .. ; tar zcvf $(NAME)-$(VERSION).tar.gz $(notdir $(shell pwd))
	cd .. ; tar jcvf $(NAME)-$(VERSION).tar.bz2 $(notdir $(shell pwd))

package: archive
	dpkg-buildpackage -rfakeroot
	fakeroot debian/rules clean
	mv ../$(NAME)-$(VERSION).tar.bz2 $(RPMSOURCES)
	mv ../$(NAME)-$(VERSION).tar.gz $(RPMSOURCES)
	rpm -ba rpm/brillant-bphox.spec
