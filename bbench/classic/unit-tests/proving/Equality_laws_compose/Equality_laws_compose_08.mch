MACHINE Equality_laws_compose_08
SETS s;t;u
CONSTANTS p,r,v
PROPERTIES r : s <-> t & v <: t & p : t <-> u 
ASSERTIONS (r;(v <<| p)) = ((r |>> v);p)
END
