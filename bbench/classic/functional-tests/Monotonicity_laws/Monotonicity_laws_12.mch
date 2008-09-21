MACHINE Monotonicity_laws_12
SETS ss;tt
CONSTANTS pp,rr,uu,vv
PROPERTIES 
  pp : ss <-> tt & vv <: ss
& rr : ss <-> tt & uu <: vv
ASSERTIONS (uu <: vv & rr <: pp) => ((uu<|rr) <: (vv<|pp))
END
