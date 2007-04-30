MACHINE Equality_laws_domsub_05
SETS s;t
CONSTANTS u,v,r
PROPERTIES u <: s & v <: s & r : s <-> t
ASSERTIONS u <<| ( v <| r) = (v - u) <| r
END
