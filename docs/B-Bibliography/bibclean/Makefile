#!/usr/bin/make -f

all:
	./make-citations
	latex main
	bibtex main
	latex main
	latex main

clean:
	-rm -f *.aux *.bbl *.blg *.dvi *.log
