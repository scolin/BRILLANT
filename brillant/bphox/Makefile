#!/usr/bin/make -f
# $Id$

MAKE=make -s 

# default is to help user ...
help: 
	@echo "make all : Build the librairies of B/PhoX"
	@echo "make install : Install B/PhoX on GNU/Linux"
	@echo "make help : Display this elp message"

all: 
	cd bin ; $(MAKE) all
	cd xsl ; $(MAKE) all
	cd lib ; $(MAKE) all
#	cd chronos ; $(MAKE) all ARCH=native

install:
	cd bin ; $(MAKE)  install
	cd xsl ; $(MAKE)  install
	cd lib ; $(MAKE)  install 
#	cd chronos ; $(MAKE)  install 

clean:
	cd bin ; make clean
	cd xsl ; make clean
	cd lib ; make clean
#	cd chronos ; make clean

