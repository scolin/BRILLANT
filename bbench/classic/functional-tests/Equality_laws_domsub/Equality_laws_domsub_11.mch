MACHINE Equality_laws_domsub_11
SETS s;t;z
CONSTANTS p,q,u,v
PROPERTIES u <: t & v <: z & p : s <-> t & q : s <-> z
ASSERTIONS (p |>> u) >< (q |>> v) <: (p >< q) |>> (u*v)
END
