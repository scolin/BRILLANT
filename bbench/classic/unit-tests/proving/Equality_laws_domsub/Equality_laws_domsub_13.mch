MACHINE Equality_laws_domsub_13
SETS s;t
CONSTANTS p,q,u
PROPERTIES u <: s & p : s <-> t & q : s <-> t
ASSERTIONS u <<| (p \/ q) = (u <<| p) \/ (u <<| q)
END
