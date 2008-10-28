MACHINE Inclusion_laws_21
SETS ss;tt
CONSTANTS uu,vv,rr
PROPERTIES rr : ss <-> tt & uu <: ss & vv <: ss
ASSERTIONS (rr[uu /\ vv]) <: (rr[uu] /\ rr[vv])
END
