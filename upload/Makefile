#!/usr/bin/make -f

PROJECT=brillant
USER=gmariano
MODULE=bcaml

TAG=$(shell date -I)

# !!!!ATTENTION aux options de rsync !!!!
OPTS=
#OPTS+=--delete 
# archive verbose recursive update
OPTS+=-avvr
OPTS+=--rsh="ssh"
OPTS+=--exclude-from="rsync.exclude"
#OPTS+=--delete-excluded
OPTS+=--links
OPTS+=--delete
OPTS+=--delete-excluded

CVSHOST=cvs.gna.org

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
	cd snapcvs ; wget http://$(CVSHOST)/daily/$(PROJECT).tar.gz ; mv $(PROJECT).tar.gz $(TAG)-$(PROJECT).tar.gz



