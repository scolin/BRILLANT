
DOCUMENT=test

LATEX= TEXINPUTS=./packages:$$TEXINPUTS latex
PDFLATEX= TEXINPUTS=./packages:$$TEXINPUTS pdflatex

LATEXCLEAN = $(DOCUMENT).idx $(DOCUMENT).bbl $(DOCUMENT).aux $(DOCUMENT).log $(DOCUMENT).blg $(DOCUMENT).toc $(DOCUMENT).out   
LATEXCLEAN+= $(DOCUMENT).mtc* $(DOCUMENT).ind $(DOCUMENT).bmt $(DOCUMENT).ilg $(DOCUMENT).ptc* $(DOCUMENT).lof $(DOCUMENT).lot $(DOCUMENT).flg .latex-done
LATEXCLEAN+= $(DOCUMENT).mlf* $(DOCUMENT).mlt* 

LATEXCLEAN+= bu*.bbl bu*.aux bu*.blg texput.log

LATEXPURGE = $(DOCUMENT).ps $(DOCUMENT).dvi $(DOCUMENT).pdf

THISMAKE=./Makefile

all: single

help:
	@grep \#\# $(THISMAKE)

single: 		## Compilation LaTeX uniquement
	$(LATEX) $(DOCUMENT)

dvi: single

full:			## La totale (latex bibtex latex^3)
	$(LATEX) $(DOCUMENT)
ps: dvi			## Dvips
	dvips -o $(DOCUMENT).ps $(DOCUMENT).dvi

pdf: ps			## Du PS au PDF
	ps2pdf $(DOCUMENT).ps $(DOCUMENT).pdf

pdflatex:		## Compilation pdflatex
	$(PDFLATEX) $(DOCUMENT)

clean:
	-rm -f $(LATEXCLEAN)

purge: clean
	-rm -f $(LATEXPURGE)
