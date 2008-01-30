#!/usr/bin/make -f

TOPPATH=../..

include $(TOPPATH)/bcaml/make/Makefile.conf

file = bxml
from = rnc
to = 

DTD = $(file:=.dtd)
XSD = $(file:=.xsd)
RNG = $(file:=.rng)
RNC = $(file:=.rnc)
ALL = $(DTD) $(XSD) $(RNG) $(RNC)

all: $(filter-out $(file).$(from),$(ALL))

install:
	$(INSTALL_DATA) AMN.dtd $(datadir)
help: 
	@echo "launching 'make build' converts $(file:=.$(from)) to $(file:=.$(to))"
	@echo "launching 'make clean' deletes files $(file:=.$(from)~) and $(file:=.$(to))"

clean: 
	rm -f $(file).$(from)~ $(filter-out $(file).$(from),$(ALL)) Makefile~

.SUFFIXES: .dtd .xsd .rng .rnc .xml


#SC: il doit y avoir plus élégant, en se basant sur les suffixes

#Conditional parts to avoid circular definitions, such as dtd -> rnc
#-> dtd. Decision is based on the extension of the source file

ifeq ($(filter xsd,$(from)),)
.dtd.xsd:
	trang -I dtd -O xsd $< $@

.rng.xsd:
	trang -I rng -O xsd $< $@

.rnc.xsd:
	trang -I rnc -O xsd $< $@

.xml.xsd:
	trang -I xml -O xsd $< $@
endif

ifeq ($(filter rng,$(from)),)
.dtd.rng:
	trang -I dtd -O rng $< $@

.xsd.rng:
	trang -I xsd -O rng $< $@

.rnc.rng:
	trang -I rnc -O rng $< $@

.xml.rng:
	trang -I xml -O rng $< $@
endif


ifeq ($(filter rnc,$(from)),)
.dtd.rnc:
	trang -I dtd -O rnc $< $@

.xsd.rnc:
	trang -I xsd -O rnc $< $@

.rng.rnc:
	trang -I rng -O rnc $< $@

.xml.rnc:
	trang -I xml -O rnc $< $@
endif


ifeq ($(filter dtd,$(from)),)
.xsd.dtd:
	trang -I xsd -O dtd $< $@

.rng.dtd:
	trang -I rng -O dtd $< $@

.rnc.dtd:
	trang -I rnc -O dtd $< $@

.xml.dtd:
	trang -I xml -O dtd $< $@
endif

