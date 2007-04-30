MACHINE Equality_laws_dom_10
SETS s;t
CONSTANTS p,q
PROPERTIES p : s <-> t & q : s <-> t
ASSERTIONS dom(p <+ q) = dom(p) \/ dom(q)
END
