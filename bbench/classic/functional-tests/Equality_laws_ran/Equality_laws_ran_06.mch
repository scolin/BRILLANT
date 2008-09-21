MACHINE Equality_laws_ran_06
SETS ss;tt
CONSTANTS uu,rr
PROPERTIES uu <: ss & rr : ss <-> tt
ASSERTIONS ran(uu <| rr) = rr[uu]
END
