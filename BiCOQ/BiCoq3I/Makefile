#!/usr/bin/make -f



FILES+=$(shell find . -name "*.v")

BASEFILES=$(FILES:.v=)

MODULE=BiCoq3I 

#all: $(MODULE).vo
all: $(FILES:.v=.vo)

-include $(MODULE).depend

-include ../Make-coq.common

