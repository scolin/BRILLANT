#!/usr/bin/make -f

all:
	./make-citations
	latex main
	bibtex main
	latex main
	latex main

clean:
	-rm -f *.aux *.bbl *.blg *.dvi main.log

# Correct upper Bmethod.bib, look errors, correct upper Bmethod.bib, rinse
# and repeat until no more errors : then the Bmethod.bib produced here can
# replace ../Bmethod.bib (if you like the format)
bibclean:
	bibclean -max-width 0 -no-fix-names -error-log Bmethod.log ../Bmethod.bib >Bmethod.bib
