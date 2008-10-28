MACHINE Equality_laws_domres_11
SETS ss;tt;ww;zz
CONSTANTS pp,qq,uu,vv
PROPERTIES uu <: ss & vv <: tt & pp : ss <-> ww & qq : tt <-> zz
ASSERTIONS (uu*vv) <| (pp || qq) = ((uu <| pp) || (vv <| qq))
END
