MACHINE Monotonicity_laws_15
SETS ss;tt
CONSTANTS pp,rr,uu,vv
PROPERTIES 
  pp : ss <-> tt & uu <: tt
& rr : ss <-> tt & vv <: uu
ASSERTIONS (rr <: pp & vv <: uu) => ((rr|>>uu) <: (pp|>>vv))
END
