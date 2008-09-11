
FILES=\
 Blogic.v\
 Bdatatypes.v\
 Bset.v\
 Brelations.v\
 Bfunctions.v\
 Bsequences.v\
 Bmisc.v\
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
