MACHINE Equality_laws_ran_06
SETS s;t
CONSTANTS u,r
PROPERTIES u <: s & r : s <-> t
ASSERTIONS ran(u <| r) = r[u]
END
