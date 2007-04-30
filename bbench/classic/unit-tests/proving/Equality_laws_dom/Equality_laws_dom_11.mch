MACHINE Equality_laws_dom_11
SETS s;t;u
CONSTANTS p,q
PROPERTIES p : s <-> t & q : s <-> u
ASSERTIONS dom(p >< q) = dom(p) /\ dom(q)
END
