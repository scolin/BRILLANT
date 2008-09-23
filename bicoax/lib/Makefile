
FILES=\
 Bbasic.v\
 Bderived_constructs.v\
 Brelations.v\
 Bfunctions.v\
 Bdatatypes.v\
 Bconstructions.v\
 Bsequences.v\
 Bmisc.v\
 Blib.v\
 eBnotations.v

#all: $(FILES:.v=.vo)
all: Blib.vo eBnotations.vo

-include Blib.depend

%.vo: %.v
	coqc $<

Blib.depend: $(FILES)
	coqdep $^ >$@

clean:
	-rm -f $(FILES:.v=.vo) Blib.depend
