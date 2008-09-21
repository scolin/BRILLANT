MACHINE Monotonicity_laws_17
SETS s;t
CONSTANTS h,q,p
PROPERTIES
  h : s <-> t & q : s <-> t
& p : s <-> t
ASSERTIONS (p <: h) => ((p<+q) <: (h<+q))
END
