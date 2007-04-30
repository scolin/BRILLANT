MACHINE Equality_laws_ran_10
SETS s;t
CONSTANTS p,q
PROPERTIES p : s <-> t & q : s <-> t
ASSERTIONS ran(p <+ q) = ran(dom(q) <<| p) \/ ran(q)
END
