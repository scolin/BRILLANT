MACHINE Equality_laws_domres_04
SETS s
CONSTANTS u,v
PROPERTIES u <: s & v <: s
ASSERTIONS u <| id(v) = id(u /\ v)
END
