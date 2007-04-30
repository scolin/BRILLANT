MACHINE Equality_laws_ran_04
SETS s;t;u
CONSTANTS p,q
PROPERTIES p : s <-> t & q : t <-> u & dom(q) <: ran(p)
ASSERTIONS ran(p;q) = ran(q)
END
