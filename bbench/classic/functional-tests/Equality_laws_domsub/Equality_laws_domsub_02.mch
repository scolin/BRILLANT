MACHINE Equality_laws_domsub_02
SETS ss;tt
CONSTANTS uu,rr
PROPERTIES uu <: ss & rr : ss <-> tt & rr~ : tt +-> ss
ASSERTIONS uu <<| rr = rr |>> rr[uu]
END
