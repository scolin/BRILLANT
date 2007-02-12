#!/usr/bin/make

SOURCE = bphox

VERSION = 0.1

build:
	@latex $(SOURCE)
	@bibtex $(SOURCE)
	@latex $(SOURCE)
	@latex $(SOURCE)
	@dvips -o $(SOURCE:=.ps) $(SOURCE)
	@ps2pdf $(SOURCE:=.ps) $(SOURCE:=.pdf)
	@hevea -fix $(SOURCE:=.hva) $(SOURCE:=.tex)

install:

remove:

archive: 
	@cd .. ; tar zcvf $(SOURCE)-$(VERSION).tar.gz $(notdir $(shell pwd))

clean:
	@rm -f Makefile~ library.tex~ 
	@rm -f $(SOURCE:=.bib~) $(SOURCE:=.tex~) $(SOURCE:=.log) $(SOURCE:=.aux) 
	@rm -f $(SOURCE:=.toc) $(SOURCE:=.lof) $(SOURCE:=.out)
	@rm -f $(SOURCE:=.bbl) $(SOURCE:=.blg) 
	@rm -f $(SOURCE:=.ind) $(SOURCE:=.idx) 
	@rm -f $(SOURCE:=.haux) $(SOURCE:=.htoc) $(SOURCE:=.image.tex) 
	@rm -f $(SOURCE:=.dvi) $(SOURCE:=.ps) $(SOURCE:=.pdf) $(SOURCE)*.png $(SOURCE:=.html) 

.SUFFIXES:
.SUFFIXES: .tex .bib .bbl .idx .ind .glo .gls .gdf .gxs .glx .dvi .ps .pdf .html

.tex.dvi : 
	latex $< 

.bib.bbl : 
	bibtex $<

.idx.ind : 
	makeindex $<

.glo.gls : 
	makeindex -s gglo.ist -o $@ $<

.gdf.gxs :
	glosstex $@ $<

.gxs.glx :
	makeindex $< -o $@ -s glosstex.ist

.dvi.ps : 
	dvips -t a4 -o $@ $<

.ps.pdf : 
	ps2pdf $< $@

.tex.html:
	hevea -fix $<
