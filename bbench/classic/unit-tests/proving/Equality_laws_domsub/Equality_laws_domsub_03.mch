MACHINE Equality_laws_domsub_03
SETS s;t
CONSTANTS p,r,u
PROPERTIES u <: s & r : s <-> t & p : t <-> u
ASSERTIONS u <<| (r;p) = ((u <<| r);p)
END
