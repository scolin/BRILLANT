MACHINE Monotonicity_laws_09
SETS s;t
CONSTANTS r,p
PROPERTIES p : s <-> t & r : s <-> t
ASSERTIONS (r <: p) => (ran(r) <: ran(p))
END
