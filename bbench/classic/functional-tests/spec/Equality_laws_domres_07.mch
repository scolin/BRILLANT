MACHINE Equality_laws_domres_07
SETS ss;tt
CONSTANTS uu,vv,rr
PROPERTIES uu <: ss & vv <: ss & rr : ss <-> tt
ASSERTIONS uu <| ( vv <<| rr) = (uu - vv) <| rr
END
