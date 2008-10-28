MACHINE Inclusion_laws_22
SETS ss;tt
CONSTANTS uu,vv,rr
PROPERTIES rr : ss <-> tt & uu <: ss & vv <: ss
ASSERTIONS (rr[uu] - rr[vv]) <: (rr[uu - vv])
END
