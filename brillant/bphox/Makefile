#!/usr/bin/make -f

MAKE = make -s --no-print-directory

NAME = brillant-bphox
VERSION = 0.1

help: 
	@echo "make build : Build the librairies of B/PhoX"
	@echo "make install : Install B/PhoX on GNU/Linux"
	@echo "make archive : Create Gunzipped Tar archives"
	@echo "make package : Create Debian packages"
	@echo "make help : Display this help message"

all: build

build: 
	cd bin ; $(MAKE) build
	cd xsl ; $(MAKE) build
	cd lib ; $(MAKE) build

install:
	cd bin ; $(MAKE) install
	cd xsl ; $(MAKE) install
	cd lib ; $(MAKE) install 

clean:
	cd bin ; $(MAKE) clean
	cd xsl ; $(MAKE) clean
	cd lib ; $(MAKE) clean
	rm -f Makefile~

archive: clean
	cd .. ; tar zcvf $(notdir $(shell pwd)).tar.gz $(notdir $(shell pwd))
	cd .. ; tar jcvf $(notdir $(shell pwd)).tar.bz2 $(notdir $(shell pwd))

package: 
	dpkg-buildpackage -rfakeroot
	fakeroot debian/rules clean
