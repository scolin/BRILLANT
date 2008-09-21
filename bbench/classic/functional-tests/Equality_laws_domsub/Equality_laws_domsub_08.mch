MACHINE Equality_laws_domsub_08
SETS ss;tt
CONSTANTS uu,ww,rr
PROPERTIES uu <: ss & rr : ss <-> tt & ww <: tt
ASSERTIONS uu <<| (rr |>> ww) = (uu <<| rr) |>> ww
END
