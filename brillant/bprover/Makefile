#!/usr/bin/make

SRCDIR = src
#SRCDIR+= lib

all: build

build: 
	cd src ; make build 
#	cd lib ; make build 
	cd man ; make build 

clean: 
	rm -f Makefile~
	cd src ; make clean 
#	cd lib ; make clean
	cd man ; make clean

install: 
	cd src ; make install
#	cd lib ; make install
	cd man ; make install

package: 
	dpkg-buildpackage -rfakeroot
