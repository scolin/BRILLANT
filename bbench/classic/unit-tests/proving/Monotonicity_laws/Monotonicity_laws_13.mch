MACHINE Monotonicity_laws_13
SETS s;t
CONSTANTS u,v,p,r
PROPERTIES 
  p : s <-> t & v <: t
& r : s <-> t & u <: t
ASSERTIONS (r <: p & u <: v) => ((r|>u) <: (p|>v))
END
