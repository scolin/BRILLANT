MACHINE Monotonicity_laws_14
SETS ss;tt
CONSTANTS uu,vv,rr,pp
PROPERTIES
  pp : ss <-> tt & uu <: ss
& rr : ss <-> tt & vv <: ss
ASSERTIONS (vv <: uu & rr <: pp) => ((uu<<|rr) <: (vv<<|pp))
END
