MACHINE Inclusion_laws_25
SETS s;t
CONSTANTS p,q
PROPERTIES p : s <-> t & q : s <-> t
ASSERTIONS (ran(p /\ q)) <: (ran(p) /\ ran(q))
END
