#!/usr/bin/make -f

FILE=sosym06
FILE=draft

#include Makefile.source
#
include $(HOME)/texmf/Makefile.source

CLASS=article

HTMLDIR=html

# Code "permanent ESTAS"
CODEP=MGr

FIGDIR=figures
#
HEVEA_OPTS+= B1.hva
HEVEA_OPTS+= graphicx.hva
HEVEA_OPTS+= sosym-macros.sty

#macros/zb05-macros.sty


all:
	-$(MAKE) latex-all 
	-$(MAKE) dvips
	-$(MAKE) prosper