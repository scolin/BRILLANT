MACHINE Monotonicity_laws_16
SETS ss;tt
CONSTANTS pp,rr,uu,vv
PROPERTIES
  pp : ss <-> tt & vv <: ss
& pp : ss <-> tt & uu <: ss
ASSERTIONS (rr <: pp & uu <: vv) => (rr[uu] <: pp[vv])
END
