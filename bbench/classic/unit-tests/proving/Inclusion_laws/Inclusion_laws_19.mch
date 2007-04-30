MACHINE Inclusion_laws_19
SETS s;t;u
CONSTANTS p,q,r
PROPERTIES p : s <-> t & q : s <-> t & r : t <-> u
ASSERTIONS ((p/\q);r) <: ((p;r)/\(q;r))
END
