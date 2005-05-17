#!/usr/bin/make

SRC = 

BINDIR=$(DESTDIR)/usr/share/brillant/bprover/lib

all: build

build: $(SRC:=.xml) ../src/bprover
# 	../src/bprover -p text test.xml
# 	cat test.txt
# 	../src/bprover -p latex test.xml
# 	cat test.tex
# 	../src/bprover -p phox test.xml
# 	cat test.phx

clean: 
	rm -f Makefile~ 
	rm -f $(SRC:=.xml~)
	rm -f $(SRC:=.txt)
	rm -f $(SRC:=.tex) $(SRC:=.aux) $(SRC:=.log) $(SRC:=.dvi)
	rm -f $(SRC:=.phx)

install: $(SRC:=.txt)
	mkdir -p $(BINDIR)
	cp $(SRC:=.txt) $(BINDIR)
