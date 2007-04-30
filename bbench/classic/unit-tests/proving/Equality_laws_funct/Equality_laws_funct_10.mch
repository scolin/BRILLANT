MACHINE Equality_laws_funct_10
SETS s;t;u
CONSTANTS f,g,x
PROPERTIES f : s +-> t & g : s +-> u  & x : dom(f) /\ dom(g)
ASSERTIONS (f >< g)(x) = f(x) |-> g(x)
END
