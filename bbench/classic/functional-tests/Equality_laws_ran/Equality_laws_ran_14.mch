MACHINE Equality_laws_ran_14
SETS s;t
CONSTANTS p,q
PROPERTIES 
  p : s <-> t & q : s <-> t
& p~ : t +-> s & q : t +-> s & q |> ran(p) = p |> ran(q)
ASSERTIONS ran(p /\ q) = ran(p) /\ ran(q)
END
