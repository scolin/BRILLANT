#!/usr/bin/make -f

MAKE= make -s --no-print-directory

NAME= brillant-bphox
VERSION=0.1

THIS=./Makefile 

TAG=$(shell date -I)

TOPPATH=..

include $(TOPPATH)/bcaml/make/Makefile.conf

help: 
	@grep \#\# $(THIS)


all: build

build: 				## Build the librairies of B/PhoX
	@cd bin ; $(MAKE) build
	@cd xsl ; $(MAKE) build
	@cd lib ; $(MAKE) build

install:
	$(INSTALL) ./bin/bphox $(bindir)
	$(INSTALL_DATA) ./lib/*.ph* $(datadir)/bphox
	$(INSTALL_DATA) ./xsl/bgop2phox.xsl $(datadir)/bphox


clean:
	@cd bin ; $(MAKE) clean
	@cd xsl ; $(MAKE) clean
	@cd lib ; $(MAKE) clean
	@rm -f Makefile~

archive: clean 			## Create Gunzipped Tar archives
	cd .. ; tar zcvf $(notdir $(shell pwd))-$(TAG).tar.gz $(notdir $(shell pwd))
	cd .. ; tar jcvf $(notdir $(shell pwd))-$(TAG).tar.bz2 $(notdir $(shell pwd))
	ls -l ../*.tar.*

package: 			## Create Debian packages
	dpkg-buildpackage -rfakeroot
	fakeroot debian/rules clean

PUBDIR=../upload/

publish:
	mv ../brillant-bphox_* $(PUBDIR)/packages