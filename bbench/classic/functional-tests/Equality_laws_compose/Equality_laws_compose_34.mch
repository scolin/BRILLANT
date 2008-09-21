MACHINE Equality_laws_compose_34
SETS s;t;u;v;w;z
CONSTANTS p,q,h,k
PROPERTIES p : s <-> t & q : u <-> v & h : t <-> w & k : v <-> z 
ASSERTIONS ((p || q);(h || k)) = ((p;h) || (q;k))
END
