MACHINE Inclusion_laws_22
SETS s;t
CONSTANTS u,v,r
PROPERTIES r : s <-> t & u <: s & v <: s
ASSERTIONS (r[u] - r[v]) <: (r[u - v])
END
