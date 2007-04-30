MACHINE Equality_laws_ran_15
SETS s;t
CONSTANTS p,q
PROPERTIES 
  p : s <-> t & q : s <-> t
& p~ : t +-> s & q : t +-> s & q |> ran(p) = p |> ran(q)
ASSERTIONS ran(f - g) = ran(f) - ran(g)
END
