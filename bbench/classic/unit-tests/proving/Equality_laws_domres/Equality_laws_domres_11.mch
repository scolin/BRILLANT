MACHINE Equality_laws_domres_11
SETS s;t;w;z
CONSTANTS p,q,u,v
PROPERTIES u <: s & v <: t & p : s <-> w & q : t <-> z
ASSERTIONS (u*v) <| (p || q) = ((u <| p) || (v <| q))
END
