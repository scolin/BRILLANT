MACHINE Equality_laws_domsub_19
SETS ss,tt
CONSTANTS uu,vv
PROPERTIES uu <: ss & vv <: ss
ASSERTIONS uu <<| (vv*tt) = (vv - uu) * tt
END
