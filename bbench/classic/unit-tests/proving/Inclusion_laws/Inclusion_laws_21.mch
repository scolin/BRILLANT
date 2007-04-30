MACHINE Inclusion_laws_21
SETS s;t
CONSTANTS u,v,r
PROPERTIES r : s <-> t & u <: s & v <: s
ASSERTIONS (r[u /\ v]) <: (r[u] /\ r[v])
END
