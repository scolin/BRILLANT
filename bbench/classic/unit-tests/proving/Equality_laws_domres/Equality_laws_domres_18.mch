MACHINE Equality_laws_domres_18
SETS s,t
CONSTANTS u,v
PROPERTIES u <: s & v <: s
ASSERTIONS u <| (v*t) = (u/\v) * t
END
