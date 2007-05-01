MACHINE Equality_laws_compose_12
SETS s;t;u
CONSTANTS f,p,q
PROPERTIES f : s +-> t & p : t <-> u & q : t <-> u
ASSERTIONS (f;(p /\ q)) = (f;p) /\ (f;q) 
END
