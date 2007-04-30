MACHINE Equality_laws_domres_07
SETS s;t
CONSTANTS u,v,r
PROPERTIES u <: s & v <: s & r : s <-> t
ASSERTIONS u <| ( v <<| r) = (u - v) <| r
END
