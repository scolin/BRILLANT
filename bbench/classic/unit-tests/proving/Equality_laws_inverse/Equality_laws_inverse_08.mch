MACHINE Equality_laws_inverse_08
SETS s;t
CONSTANTS p,q
PROPERTIES p : s <-> t & q : s <-> t
ASSERTIONS (p <+ q)~ = (p~ |>> dom(q)) \/ q~
END
