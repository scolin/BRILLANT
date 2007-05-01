MACHINE Equality_laws_compose_24
SETS s;t;u
CONSTANTS p,q,r
PROPERTIES p : s <-> t & q : s <-> t & r : t <-> u & ran(q) <: dom(r)
ASSERTIONS ((p <+ q);r) = (p;r) <+ (q;r)
END
