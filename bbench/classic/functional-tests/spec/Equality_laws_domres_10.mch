MACHINE Equality_laws_domres_10
SETS ss;tt;vv
CONSTANTS pp,qq,uu
PROPERTIES uu <: ss & pp : ss <-> tt & qq : ss <-> vv
ASSERTIONS uu <| (pp >< qq) = (uu <| pp) >< (uu <| qq)
END
