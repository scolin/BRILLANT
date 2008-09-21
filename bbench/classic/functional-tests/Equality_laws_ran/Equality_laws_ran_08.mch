MACHINE Equality_laws_ran_08
SETS ss;tt
CONSTANTS uu,rr
PROPERTIES uu <: ss & rr : ss <-> tt & rr~ : tt +-> ss
ASSERTIONS ran(uu <<| rr) = ran(rr) - rr[uu]
END
