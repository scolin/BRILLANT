MACHINE Equality_laws_domres_10
SETS s;t;v
CONSTANTS p,q,u
PROPERTIES u <: s & p : s <-> t & q : s <-> v
ASSERTIONS u <| (p >< q) = (u <| p) >< (u <| q)
END
