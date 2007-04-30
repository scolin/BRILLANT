MACHINE Equality_laws_funct_04
SETS s;t
CONSTANTS f,u,x
PROPERTIES u <: s & f : s +-> t & x : u /\ dom(f)
ASSERTIONS (u <| f)(x) = f(x)
END
