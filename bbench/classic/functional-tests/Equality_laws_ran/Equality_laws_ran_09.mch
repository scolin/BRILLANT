MACHINE Equality_laws_ran_09
SETS s;t
CONSTANTS r,v
PROPERTIES r : s <-> t & v <: t
ASSERTIONS ran(r |>> v) = ran(r) - v
END
