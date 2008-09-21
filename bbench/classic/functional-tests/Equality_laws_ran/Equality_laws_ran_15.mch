MACHINE Equality_laws_ran_15
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES 
  pp : ss <-> tt & qq : ss <-> tt
& pp~ : tt +-> ss & qq : tt +-> ss & qq |> ran(pp) = pp |> ran(qq)
ASSERTIONS ran(ff - gg) = ran(ff) - ran(gg)
END
