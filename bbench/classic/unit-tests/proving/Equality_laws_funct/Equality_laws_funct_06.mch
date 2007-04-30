MACHINE Equality_laws_funct_06
SETS s;t
CONSTANTS f,u,x
PROPERTIES u <: s & f : s +-> t & x : dom(f)-u
ASSERTIONS (u <<| f)(x) = f(x)
END
