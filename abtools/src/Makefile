
TOP_PATH=..

DIRECTORIES= \
  ANTLR_TOOLS \
  DEBUGGING \
  PO \
  Predicate_Substitution \
  CODEG \
  GRAMMAR \
  PRINTING \
  TYPING \
  Interface_Texte

#CLASSES=

CLASSMAKES=$(patsubst %,abtools/%/Makefile.vars,$(strip $(DIRECTORIES)))
RULEMAKES=$(patsubst %,abtools/%/Makefile.classdeps,$(strip $(DIRECTORIES)))

include $(CLASSMAKES) 
include abtools/GRAMMAR/Makefile.gvars

include $(TOP_PATH)/make/common.template

include $(RULEMAKES) 
include abtools/GRAMMAR/Makefile.grammars 

