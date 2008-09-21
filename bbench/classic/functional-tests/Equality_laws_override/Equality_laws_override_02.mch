MACHINE Equality_laws_override_02
SETS s;t
CONSTANTS p,q
PROPERTIES p : s <-> t & q : s <-> t & dom(q) <| p = dom(p) <| q
ASSERTIONS p <+ q = p \/ q
END
