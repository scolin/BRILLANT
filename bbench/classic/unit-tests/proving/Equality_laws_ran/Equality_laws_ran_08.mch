MACHINE Equality_laws_ran_08
SETS s;t
CONSTANTS u,r
PROPERTIES u <: s & r : s <-> t & r~ : t +-> s
ASSERTIONS ran(u <<| r) = ran(r) - r[u]
END
