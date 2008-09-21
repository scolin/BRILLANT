MACHINE Monotonicity_laws_21
SETS s;t;u;v
CONSTANTS h,k,p,q
PROPERTIES
  h : s <-> t & k : u <-> v
& p : s <-> t & q : u <-> v
ASSERTIONS (p <: h & q <: k) => ((p||q) <: (h||k))
END
