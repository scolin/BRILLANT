MACHINE Equality_laws_domsub_04
SETS s
CONSTANTS u,v
PROPERTIES u <: s & v <: s
ASSERTIONS u <<| id(v) = id(v - u)
END
