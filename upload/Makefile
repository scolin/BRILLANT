#!/usr/bin/make -f

TAG=$(shell date -I)

# !!!!ATTENTION aux options de rsync !!!!
OPTS=
OPTS+=-avvr				# archive verbose recursive update
OPTS+=--rsh="ssh"			# acces ssh
OPTS+=--exclude-from="rsync.exclude"	# propre
#OPTS+=--links				# bo
OPTS+=-L
OPTS+=--delete				# !!!
#
OPTS+=--delete-excluded 		# !! 

CVSHOST=svn.gna.org

PROJECT=brillant
# Mettre dans local.gna
USER=gmariano
#
MODULE=docs
#

-include local.gna

help:
	@grep \#\# ./Makefile

test: ## test de synchro (rsync -n)
	rsync -n $(OPTS) ./$(MODULE)/ $(USER)@download.gna.org:/upload/$(PROJECT)/$(MODULE)/

all: up

up: ## local -> site Gna!
	rsync $(OPTS) ./$(MODULE)/ $(USER)@download.gna.org:/upload/$(PROJECT)/$(MODULE)/

down: ## site Gna! -> local
	rsync -avru $(USER)@download.gna.org:/upload/$(PROJECT)/$(MODULE)/ ./$(MODULE)/

snap:
	mkdir -p snapshot
#	cd snap ; wget http://$(CVSHOST)/daily/$(PROJECT).tar.gz ; mv $(PROJECT).tar.gz $(TAG)-$(PROJECT).tar.gz

	cd snapshot; wget http://$(CVSHOST)/daily/$(PROJECT)-snapshot.tar.gz



