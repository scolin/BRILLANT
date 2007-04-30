MACHINE Inclusion_laws_27
SETS s;t
CONSTANTS u,p,q
PROPERTIES p : s <-> t & q : s <-> t & u <: s
ASSERTIONS ((p /\ q)[u]) <: (p[u] /\ q[u])
END
