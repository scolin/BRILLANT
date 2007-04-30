MACHINE Equality_laws_domres_14
SETS s;t
CONSTANTS p,q,u
PROPERTIES u <: s & p : s <-> t & q : s <-> t
ASSERTIONS u <| (p - q) = (u <| p) - q
END
