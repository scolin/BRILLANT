MACHINE Equality_laws_compose_22
SETS s;t
CONSTANTS p,r,u
PROPERTIES u <: s & p : s <-> t & r : t <-> u 
ASSERTIONS ((u <<| p);r) = u <<| (p;r)
END
