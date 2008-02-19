#!/usr/bin/make -f

BIBFILE = Bmethod

OUT_DIR=output
CONF_DIR=conferences
AUTHOR_DIR=authors
YEAR_DIR=years

hascleangoals:=$(if $(sort $(filter clean,$(MAKECMDGOALS))),1)

ECHO=@

define keys
  $(patsubst %,%.keys,$(1))
endef

define crossrefs
$(shell scripts/crossrefs $(1))
endef

define years
$(shell scripts/years $(1))
endef

CONFERENCES=$(call crossrefs,$(BIBFILE).bib)

CONFERENCES_FILES=$(patsubst %,$(OUT_DIR)/$(CONF_DIR)/$(BIBFILE)-%.bib,$(CONFERENCES))
CONFERENCES_KEYS=$(patsubst %,$(OUT_DIR)/$(CONF_DIR)/%,$(call keys,$(CONFERENCES)))
CONFERENCES_HTML=$(patsubst %.bib,%.html,$(CONFERENCES_FILES))
CONFERENCES_BIBHTML=$(patsubst %.bib,%_bib.html,$(CONFERENCES_FILES))


# We exploit the fact that make can remake its included files for
# building the authors list. authors.d ensures the existence of
# $(BIBFILE).authors
ifeq "$(hascleangoals)" ""
-include authors.d
endif

AUTHORS=$(shell cut -f 2 -d ';' -s $(BIBFILE).authors)
AUTHORS_FILES=$(patsubst %,$(OUT_DIR)/$(AUTHOR_DIR)/$(BIBFILE)-%.bib,$(AUTHORS))
AUTHORS_KEYS=$(patsubst %,$(OUT_DIR)/$(AUTHOR_DIR)/%,$(call keys,$(AUTHORS)))
AUTHORS_HTML=$(patsubst %.bib,%.html,$(AUTHORS_FILES))
AUTHORS_BIBHTML=$(patsubst %.bib,%_bib.html,$(AUTHORS_FILES))

YEARS=$(call years,$(BIBFILE).bib)

YEARS_FILES=$(patsubst %,$(OUT_DIR)/$(YEAR_DIR)/$(BIBFILE)-%.bib,$(YEARS))
YEARS_KEYS=$(patsubst %,$(OUT_DIR)/$(YEAR_DIR)/%,$(call keys,$(YEARS)))
YEARS_HTML=$(patsubst %.bib,%.html,$(YEARS_FILES))
YEARS_BIBHTML=$(patsubst %.bib,%_bib.html,$(YEARS_FILES))

# Note: these functions take the last matching name ("tail -n 1"),
# hence if there are homonyms among the authors, or people for who the
# translated filename is identical (Colin and C{\" o}l{\' \i}n), for
# instance, then only the last will appear.

# These functions are strongly dependent on the format of
# $(BIBFILE).authors, hence also on scripts/make_authors_list

# $(call gettexname,author_fname,<file.authors>)
define gettexname
$(shell grep $(1) $(2) |
  sort |
  tail -n 1 |
  cut -f 1 -d ';' -s 
)
endef

# $(call getutf8name,author_fname,<file.authors>)
define getutf8name
$(shell grep $(1) $(2) |
  sort |
  tail -n 1 |
  cut -f 3 -d ';' -s
)
endef

# $(call getbib2bibname,author_fname,<file.authors>)
define getbib2bibname
$(shell grep $(1) $(2) |
  sort |
  tail -n 1 |
  cut -f 4 -d ';' -s
)
endef

# We want to keep all intermediate files
.SECONDARY:

help:
	$(ECHO)echo Beware, \"all\" generates a ton of files -- ok, in the \"$(OUT_DIR)\" directory, but still
	$(ECHO)echo To clean absolutely everything: \"clean\" \(recursively removes \"$(OUT_DIR)\" directory \)
	$(ECHO)echo To clean everything *but* the generated files \(*.bib, *.keys, *.html\): \"mostlyclean\"

all: conferences authors years

authors.d: $(BIBFILE).authors
	$(ECHO)touch $@

%.authors: %.bib
# We do a list of first authors only
	$(ECHO)scripts/make_authors_list first $< $@


conferences-bib: $(CONFERENCES_FILES)
conferences-keys: $(CONFERENCES_KEYS)
conferences-html: $(CONFERENCES_HTML) $(CONFERENCES_BIBHTML)
conferences: conferences-bib conferences-keys conferences-html

authors-bib: $(AUTHORS_FILES)
authors-keys: $(AUTHORS_KEYS)
authors-html: $(AUTHORS_HTML) $(AUTHORS_BIBHTML)
authors: authors-bib authors-keys authors-html

years-bib: $(YEARS_FILES)
years-keys: $(YEARS_KEYS)
years-html: $(YEARS_HTML) $(YEARS_BIBHTML)
years: years-bib years-keys years-html


%.keys: $(BIBFILE)-%.bib
	$(ECHO)echo Generating keys: $* \(from $<\)
	$(ECHO)bib2bib -q -oc $@ $< >/dev/null

$(OUT_DIR)/$(CONF_DIR)/$(BIBFILE)-%.bib: $(BIBFILE).bib
	$(ECHO)if [ ! -d "$(dir $@)" ]; then mkdir -p "$(dir $@)"; fi
	$(ECHO)echo Generating Conferences: $*
	$(ECHO)bib2bib -q -ob $@ -c 'crossref : "$*"' $< >/dev/null 2>&1

$(OUT_DIR)/$(CONF_DIR)/$(BIBFILE)-%.html \
$(OUT_DIR)/$(CONF_DIR)/$(BIBFILE)-%_bib.html \
 : $(OUT_DIR)/$(CONF_DIR)/$(BIBFILE)-%.bib
	$(ECHO)echo Generating Conferences in html and _bib.html: $*
	$(ECHO)cd $(dir $@) && bibtex2html -q -t "B-Method @ $*" $(notdir $<)

$(OUT_DIR)/$(AUTHOR_DIR)/$(BIBFILE)-%.bib: $(BIBFILE).bib
	$(ECHO)if [ ! -d "$(dir $@)" ]; then mkdir -p "$(dir $@)"; fi
	$(ECHO)echo Generating Authors: $(call getutf8name,$*,$(BIBFILE).authors) \(from normalised form: $*\)
	$(ECHO)bib2bib -q -ob $@ -c 'author : "$(call getbib2bibname,$*,$(BIBFILE).authors)\b"' $< >/dev/null 2>&1

$(OUT_DIR)/$(AUTHOR_DIR)/$(BIBFILE)-%.html \
$(OUT_DIR)/$(AUTHOR_DIR)/$(BIBFILE)-%_bib.html \
 : $(OUT_DIR)/$(AUTHOR_DIR)/$(BIBFILE)-%.bib
	$(ECHO)echo Generating Authors in html and _bib.html: $(call getutf8name,$*,$(BIBFILE).authors) \(from normalised form: $*\)
	$(ECHO)cd $(dir $@) && bibtex2html -q -t "B-Method by $(call getutf8name,$*,$(BIBFILE).authors)" $(notdir $<)

$(OUT_DIR)/$(YEAR_DIR)/$(BIBFILE)-%.bib: $(BIBFILE).bib
	$(ECHO)if [ ! -d "$(dir $@)" ]; then mkdir -p "$(dir $@)"; fi
	$(ECHO)echo Generating Years: $*
	$(ECHO)bib2bib -q -ob $@ -c 'year : "$*"' $< >/dev/null  2>&1

$(OUT_DIR)/$(YEAR_DIR)/$(BIBFILE)-%.html \
$(OUT_DIR)/$(YEAR_DIR)/$(BIBFILE)-%_bib.html \
 : $(OUT_DIR)/$(YEAR_DIR)/$(BIBFILE)-%.bib
	$(ECHO)echo Generating Years in html and _bib.html: $*
	$(ECHO)cd $(dir $@) && bibtex2html -q -t "B-Method in $*" $(notdir $<)


clean: mostlyclean
	$(ECHO)-rm -rf $(OUT_DIR)

distclean: clean

mostlyclean:
	$(ECHO)-rm -f $(BIBFILE).authors authors.d

maintainer-clean: distclean

# Emacs variables
# 
# Local Variables:
# mode:makefile
# End:
