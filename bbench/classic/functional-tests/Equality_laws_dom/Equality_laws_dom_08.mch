MACHINE Equality_laws_dom_08
SETS ss;tt
CONSTANTS uu,rr
PROPERTIES uu <: ss & rr : ss <-> tt
ASSERTIONS dom(uu <<| rr) = (dom(rr) - uu)
END
