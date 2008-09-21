MACHINE Equality_laws_domres_18
SETS ss,tt
CONSTANTS uu,vv
PROPERTIES uu <: ss & vv <: ss
ASSERTIONS uu <| (vv*tt) = (uu/\vv) * tt
END
