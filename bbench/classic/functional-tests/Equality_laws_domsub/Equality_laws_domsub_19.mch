MACHINE Equality_laws_domsub_19
SETS s,t
CONSTANTS u,v
PROPERTIES u <: s & v <: s
ASSERTIONS u <<| (v*t) = (v - u) * t
END
