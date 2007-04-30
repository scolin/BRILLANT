MACHINE Equality_laws_domsub_10
SETS s;t;v
CONSTANTS p,q,u
PROPERTIES u <: s & p : s <-> t & q : s <-> v
ASSERTIONS (u <<| p) >< (u <<| q) = u <<| (p >< q)
END
