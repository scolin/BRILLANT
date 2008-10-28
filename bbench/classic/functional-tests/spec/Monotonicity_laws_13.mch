MACHINE Monotonicity_laws_13
SETS ss;tt
CONSTANTS uu,vv,pp,rr
PROPERTIES 
  pp : ss <-> tt & vv <: tt
& rr : ss <-> tt & uu <: tt
ASSERTIONS (rr <: pp & uu <: vv) => ((rr|>uu) <: (pp|>vv))
END
