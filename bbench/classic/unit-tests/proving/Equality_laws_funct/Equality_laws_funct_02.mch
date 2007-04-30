MACHINE Equality_laws_funct_02
SETS s;t;u
CONSTANTS p,q,x
PROPERTIES p : s +-> t & q : t +-> u & x : dom(p;q)
ASSERTIONS (p;q)(x) = q(p(x))
END
