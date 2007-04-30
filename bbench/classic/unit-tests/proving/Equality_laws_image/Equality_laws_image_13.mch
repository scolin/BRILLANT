MACHINE Equality_laws_image_13
SETS s;t
CONSTANTS p,q,u
PROPERTIES p : s <-> t & q : s <-> t & p~ : t +-> s & q~ : t +-> s & u <: s & (p |> ran(q)) = (q |> ran(p))
ASSERTIONS (p /\ q)[u] = p[u] /\ q[u]
END
