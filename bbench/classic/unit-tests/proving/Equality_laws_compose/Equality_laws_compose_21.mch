MACHINE Equality_laws_compose_21
SETS s;t
CONSTANTS p,r,v
PROPERTIES p : s <-> t & v <: t & r : t <-> u 
ASSERTIONS ((p |> v);r) = (p;(v <| r))
END
