
FILES=\
 Bprop_def.v\
 Bprop_thm.v\
 Bbool_def.v\
 Bbool_thm.v\
 Bnum_def.v\
 Bnum_thm.v\
 Bset_def.v\
 Bset_thm.v\
 Bprod_def.v\
 Bprod_thm.v\
 Brel_def.v\
 Brel_thm.v\
 Bfun_def.v\
 Bfun_thm.v\
 Bseq_def.v\
 Bseq_thm.v\
 Bmisc_thm.v\
 Blib.v

#all: $(FILES:.v=.vo)
all: Blib.vo

-include Blib.depend

%.vo: %.v
	coqc $<

Blib.depend: $(FILES)
	coqdep $^ >$@

clean:
	-rm -f $(FILES:.v=.vo) Blib.depend
