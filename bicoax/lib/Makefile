
FILES=\
 Blogic.v\
 Bdatatypes.v\
 Bset.v\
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
