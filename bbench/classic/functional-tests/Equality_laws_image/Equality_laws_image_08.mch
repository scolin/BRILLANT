MACHINE Equality_laws_image_08
SETS s;t
CONSTANTS p,q,u
PROPERTIES p : s <-> t & q : s <-> t & u <: s 
ASSERTIONS (p <+ q)[u] = (dom(q)<<|p)[u] \/ q[u]
END
