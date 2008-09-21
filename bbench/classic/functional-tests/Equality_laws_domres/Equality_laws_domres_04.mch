MACHINE Equality_laws_domres_04
SETS ss
CONSTANTS uu,vv
PROPERTIES uu <: ss & vv <: ss
ASSERTIONS uu <| id(vv) = id(uu /\ vv)
END
