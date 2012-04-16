
SHELL := /bin/bash
RUNDIR := $(shell pwd)
ifndef TOP
TOP := $(shell rd=$(RUNDIR); top=$$rd; \
               until [ -r $$top/Rules.top ]; do \
                 oldtop=$$top; \
                 cd ..; top=`pwd`; \
                 if [ $$oldtop = $$top ]; then \
                   top=$$rd; break; \
                 fi; \
               done; \
               echo $$top)
endif

MK := $(TOP)/mk
include $(MK)/conf.mk

.DEFAULT_GOAL := sub_dir

define generate_top_targets
.PHONY: local_$(1) sub_$(1) full_$(1)
local_$(1): local_$(1)_$(RUNDIR)
sub_$(1): all_$(1)_$(RUNDIR)
full_$(1): all_$(1)_$(TOP)
endef

generic_targets:=dir \
  install_byte install_nati \
  uninstall_byte uninstall_nati \
  tex dvi ps pdf \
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
-include $(1)
endef

ifneq ($(filter local_clean_% sub_clean_% full_clean_% local_clean sub_clean full_clean clean,$(MAKECMDGOALS)),)
# Do nothing = do not include depend.mk if we are cleaning
else ifeq ($(filter full_%,$(MAKECMDGOALS)),)
# We are doing something, in a local directory
$(foreach d,$(DEPENDS_ON_$(RUNDIR)),$(eval $(call finally_include,$(d))))
else
# We are doing something for the full sources
$(foreach d,$(DEPENDS_ON_$(TOP)),$(eval $(call finally_include,$(d))))
endif

# The following are the targets supposed to be found in any Makefile
# for a GNU project
# all
# install
# install-html
# install-dvi
# install-ps
# install-pdf
# uninstall
# install-strip
# clean
# distclean
# mostlyclean
# maintainerclean
# TAGS
# info
# dvi
# html
# pdf
# ps
# dist
# check
# installcheck
# installdirs


# This is just a convenience - to let you know when make has stopped
# interpreting make files and started their execution.
$(info Rules generated...)
