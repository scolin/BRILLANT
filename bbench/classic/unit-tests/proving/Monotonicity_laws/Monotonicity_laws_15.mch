MACHINE Monotonicity_laws_15
SETS s;t
CONSTANTS p,r,u,v
PROPERTIES 
  p : s <-> t & u <: t
& r : s <-> t & v <: u
ASSERTIONS (r <: p & v <: u) => ((r|>>u) <: (p|>>v))
END
