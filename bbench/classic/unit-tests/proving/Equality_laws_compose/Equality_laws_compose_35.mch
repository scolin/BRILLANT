MACHINE Equality_laws_compose_35
SETS s;t;u;v;w
CONSTANTS p,q,h,k
PROPERTIES p : s <-> t & q : s <-> u & h : t <-> v & k : u <-> w
ASSERTIONS ((p >< q);(h || k)) = (p;h) >< (q;k)
END
