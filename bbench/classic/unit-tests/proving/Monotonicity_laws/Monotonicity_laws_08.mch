MACHINE Monotonicity_laws_08
SETS s;t
CONSTANTS r,p
PROPERTIES p : s <-> t & r : s <-> t
ASSERTIONS (r <: p) => (dom(r) <: dom(p))
END
