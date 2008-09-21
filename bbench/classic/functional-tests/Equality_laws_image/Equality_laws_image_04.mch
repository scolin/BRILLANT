MACHINE Equality_laws_image_04
SETS s;t
CONSTANTS r,u,v
PROPERTIES u <: s & r : s <-> t & v <: s
ASSERTIONS (u <| r)[v] = r[u /\ v]
END
