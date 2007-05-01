MACHINE Equality_laws_domsub_12
SETS s;t;w;z
CONSTANTS p,q,u,v
PROPERTIES u <: s & v <: t & p : s <-> w & q : t <-> z
ASSERTIONS ((u <<| p) || (v <<| q)) <: (u*v) <<| (p || q)
END
