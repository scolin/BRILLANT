MACHINE Monotonicity_laws_18
SETS s;t;u
CONSTANTS p,q,h,k
PROPERTIES
  h : s <-> t & k : s <-> u
& p : s <-> t & q : s <-> u
ASSERTIONS (p <: h & q <: k) => ((p><q) <: (h><k))
END
