# $State$ $Date$ $Revision$

MAKETEXT= $(AWK) -f ../tools/phoxx.awk
MAKETEX = $(AWK) -f ../tools/phox_tex.awk

include ../config

.SUFFIXES :
.SUFFIXES : .phx .pht .tex .dvi .ps

SRCS = $(shell cd ../lib ; ls *.phx)

VPATH = ../lib

all: text doc.dvi doc.ps libdoc.dvi libdoc.ps

.phx.pht:
	- rm -f $@; \
	$(MAKETEXT) $< > $@

.phx.tex:
	- rm -f $@; \
	$(MAKETEX) ../lib/$< > tmp.phx; \
	export PHOXPATH=../lib; \
	../src/$(PHOXVERS) -c tmp.phx; \
	rm -f tmp.phx ; \
	mv tmp.doc.tex $@ 

.tex.dvi:
	- export TEXINPUTS=../tex:; \
	touch $(<:.tex=).ind; \
	latex $<; \
	../tex/$(PRETTYVERS) $(<:.tex=); \
	bibtex $(<:.tex=); \
	makeindex $(<:.tex=).idx; \
	latex $<; \
	../tex/$(PRETTYVERS) $(<:.tex=); \
	makeindex $(<:.tex=).idx; \
	latex $<
 
.dvi.ps:
	dvips -o $@ $<

text: $(SRCS:.phx=.pht)

tex: $(SRCS:.phx=.tex)

#tex: $(SRCS:.phx=.tex) 
#	mv -f $(SRCS:.phx=.tex)  TEX/

examples.phi: examples.phx ../src/$(PHOXVERS) 
	export PHOXPATH=../lib; \
	../src/$(PHOXVERS) -I ../lib -c examples.phx

basic.phi: basic.phx ../src/$(PHOXVERS) 
	export PHOXPATH=../lib; \
	../src/$(PHOXVERS) -I ../lib -c basic.phx

doc.dvi: *.tex *.bib examples.phi basic.phi

htmldoc: doc.dvi
	latex2html doc.tex

libdoc.dvi: tex

clean:
	- ../tools/cleandir .; \
	rm -f *.aux *.toc *.bbl *.blg *.log *.idx *.pin *.pout \
	   *.ilg *.ind *.pho *.phi doc/TMP_* doc/images.* doc/*.pl \
           *.*.tex TEX/* $(SRCS) $(SRCS:.phx=.tex) *.dview *.wiz .\#* \
           *.fmt ; \
	rm -rf .advi* _whizzy_* ._whizzy_*


veryclean: clean
	- rm -f *.dvi *.ps $(SRCS:.phx=.pht); rm -rf doc 

install: # doc.dvi doc.ps libdoc.dvi libdoc.ps $(SRCS:.phx=.pht)
	if test -d $(TEXTDOCDIR); then : ; else mkdir $(TEXTDOCDIR); fi; \
	if test -d $(HTMLDOCDIR); then : ; else mkdir $(HTMLDOCDIR); fi; \
	cp *.pht $(TEXTDOCDIR); \
	cp doc.dvi doc.ps libdoc.dvi libdoc.ps $(DOCDIR); \
	if test -f doc/doc.html; then cp -r doc/* $(HTMLDOCDIR) ; fi









