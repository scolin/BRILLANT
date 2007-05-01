MACHINE Equality_laws_compose_03
SETS s;t;u;v
CONSTANTS p,q,r
PROPERTIES r : s <-> t & p : t <-> u & r : u <-> v
ASSERTIONS (r;(p;q)) = ((r;p);q)
END
