#!/usr/bin/make -f

PROJECT=brillant
USER=gmariano
MODULE=bcaml

TAG=$(shell date -I)

# !!!!ATTENTION aux options de rsync !!!!
OPTS=
#OPTS+=--delete 
# archive verbose recursive update
OPTS+=-avru 
OPTS+=--rsh="ssh"
OPTS+=--links

CVSHOST=cvs.gna.org

test:
	rsync -n $(OPTS) ./$(MODULE)/ $(USER)@download.gna.org:/upload/$(PROJECT)/$(MODULE)/

all: up

up:
	rsync $(OPTS) ./$(MODULE)/ $(USER)@download.gna.org:/upload/$(PROJECT)/$(MODULE)/

down:
	rsync -avru $(USER)@download.gna.org:/upload/$(PROJECT)/$(MODULE)/ ./$(MODULE)/

snap:
	cd snapcvs ; wget http://$(CVSHOST)/daily/$(PROJECT).tar.gz ; mv $(PROJECT).tar.gz $(TAG)-$(PROJECT).tar.gz



