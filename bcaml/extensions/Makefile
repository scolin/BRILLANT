# $Id$

TOPPATH=..

SUBDIRS = 
SUBDIRS+= bhll

#
help:
	@echo "Self-help of the Makefile"
	@echo "Format of the help:"
	@echo "#Purpose (double ## means mandatory for GNU make good practices)"
	@echo "Target: prerequisites"
	@echo "######################################################################"
	@GREP_OPTIONS="--color=auto" grep -B 1 '^[a-z]*\:' Makefile

##
%:
	@for i in $(SUBDIRS); \
	do \
	$(MAKE) -C $$i $@; \
	done

