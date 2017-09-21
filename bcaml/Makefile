
NATIVEWIN := $(shell echo "print_endline (string_of_bool Sys.win32)" | ocaml -stdin)

SHELL := /bin/bash
ifeq ($(strip $(NATIVEWIN)),true)
$(info Native Windows compilation detected)
RUNDIR := $(shell cygpath -m $$PWD)
ifndef TOP
TOP := $(shell rd=$(RUNDIR); top=$$rd; \
               until [ -r $$top/Rules.top ]; do \
                 oldtop=$$top; \
                 cd ..; top=`cygpath -m $$PWD`; \
                 if [ $$oldtop = $$top ]; then \
                   top=$$rd; break; \
                 fi; \
               done; \
               echo $$top)
endif
escolon=$(subst :,\:,$(1))
unescolon=$(subst \:,:,$(1))
else
$(info Unix-like (Linux, pure cygwin, etc) compilation detected)
RUNDIR := $(shell echo $$PWD)
ifndef TOP
TOP := $(shell rd=$(RUNDIR); top=$$rd; \
               until [ -r $$top/Rules.top ]; do \
                 oldtop=$$top; \
                 cd ..; top=$$PWD; \
                 if [ $$oldtop = $$top ]; then \
                   top=$$rd; break; \
                 fi; \
               done; \
               echo $$top)
endif
# We keep escaping only for native Windows compilation:
# we still want to detect colon problems on e.g. Linux
escolon=$(1)
unescolon=$(1)
endif

MK := $(TOP)/mk
include $(MK)/conf.mk


.DEFAULT_GOAL := sub_dir

define generate_top_targets
.PHONY: local_$(1) sub_$(1) full_$(1)
local_$(1): local_$(1)_$(call escolon,$(RUNDIR))
sub_$(1): all_$(1)_$(call escolon,$(RUNDIR))
full_$(1): all_$(1)_$(call escolon,$(TOP))
endef

generic_targets:=dir \
  install_byte install_nati \
  uninstall_byte uninstall_nati \
  tex dvi ps pdf html \
  install_dvi uninstall_dvi \
  install_ps uninstall_ps \
  install_pdf uninstall_pdf \
  install_html uninstall_html \
  TAGS clean

$(foreach tgt,$(generic_targets),$(eval $(call generate_top_targets,$(tgt))))

include $(MK)/skel.mk

include $(MK)/header.mk
include $(TOP)/Rules.top
include $(MK)/calc_rules.mk

include $(MK)/generic_rules.mk


define finally_include
# We add the "-" to avoid error messages, but they should still be
# remade normally
-include $(call unescolon,$(1))
endef

ifneq ($(filter local_clean_% sub_clean_% full_clean_% local_clean sub_clean full_clean clean,$(MAKECMDGOALS)),)
# Do nothing = do not include depend.mk if we are cleaning
else ifeq ($(filter full_%,$(MAKECMDGOALS)),)
# We are doing something, in a local directory
$(foreach d,$(DEPENDS_ON_$(call escolon,$(RUNDIR))),$(eval $(call finally_include,$(d))))
else
# We are doing something for the full sources
$(foreach d,$(DEPENDS_ON_$(TOP)),$(eval $(call finally_include,$(d))))
endif

# Now for the targets supposed to be found in any GNU project:
all: sub_dir

install: sub_install_nati

dvi: sub_dvi

html: sub_html

pdf: sub_pdf

ps: sub_ps

install-html: sub_install_html

install-dvi: sub_install_dvi

install-ps: sub_install_ps

install-pdf: sub_install_pdf

# TODO
# graph: depgraph

uninstall: sub_uninstall_nati

# Bad idea for bytecode executables, thus it does nothing
install_strip:

## Cleaning (cleans everything built, except configuration)
clean: sub_clean

# Cleaning and purging (deletes even configuration, keeps only sources)
distclean: clean

# like distclean, but keep libraries/binaries. Not correct at the moment
mostlyclean: clean

# clean all that can be rebuilt, thus distclean plus more
maintainerclean: distclean

## Generates a TAGS file for use with emacs/vi
TAGS: sub_TAGS

# Oops, not provided at the moment
info:

# Builds a tarball of the sources (not relevant here)
dist:

# Unit tests go here, should work even when not installed
check:

# like check, but once installed. $bindir not in path
installcheck:

# build install dirs
installdirs:


# This is just a convenience - to let you know when make has stopped
# interpreting make files and started their execution.
$(info Rules generated...)
