MACHINE Monotonicity_laws_10
SETS s;t;u
CONSTANTS p,q,h,k
PROPERTIES  
  h : s <-> t & k : t <-> u
& p : s <-> t & q : t <-> u
ASSERTIONS (p <: h & q <: k) => ((p;q) <: (h;k))
END
