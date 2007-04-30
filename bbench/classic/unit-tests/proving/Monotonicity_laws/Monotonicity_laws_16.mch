MACHINE Monotonicity_laws_16
SETS s;t
CONSTANTS p,r,u,v
PROPERTIES
  p : s <-> t & v <: s
& p : s <-> t & u <: s
ASSERTIONS (r <: p & u <: v) => (r[u] <: p[v])
END
