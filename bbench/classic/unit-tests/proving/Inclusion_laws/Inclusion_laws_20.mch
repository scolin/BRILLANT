MACHINE Inclusion_laws_20
SETS s;t;u
CONSTANTS p,q,r
PROPERTIES p : s <-> t & q : s <-> t & r : t <-> u
ASSERTIONS ((p;r) - (q;r)) <: ((p - q);r)
END
