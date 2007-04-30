MACHINE Monotonicity_laws_14
SETS s;t
CONSTANTS u,v,r,p
PROPERTIES
  p : s <-> t & u <: s
& r : s <-> t & v <: s
ASSERTIONS (v <: u & r <: p) => ((u<<|r) <: (v<<|p)))
END
