MACHINE Equality_laws_dom_06
SETS ss;tt
CONSTANTS uu,rr
PROPERTIES uu <: ss & rr : ss <-> tt
ASSERTIONS dom(uu <| rr) = (uu /\ dom(rr))
END
