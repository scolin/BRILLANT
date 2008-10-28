MACHINE Equality_laws_domsub_04
SETS ss
CONSTANTS uu,vv
PROPERTIES uu <: ss & vv <: ss
ASSERTIONS uu <<| id(vv) = id(vv - uu)
END
