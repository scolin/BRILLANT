MACHINE Equality_laws_override_01
SETS s;t
CONSTANTS p,q,r
PROPERTIES p : s <-> t & q : s <-> t & r : s <-> t 
ASSERTIONS p <+ (q <+ r) = (p <+ q) <+ r
END
