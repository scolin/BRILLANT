MACHINE Monotonicity_laws_12
SETS s;t
CONSTANTS p,r,u,v
PROPERTIES 
  p : s <-> t & v <: s
& r : s <-> t & u <: v
ASSERTIONS (u <: v & r <: p) => ((u<|r) <: (v<|p))
END
