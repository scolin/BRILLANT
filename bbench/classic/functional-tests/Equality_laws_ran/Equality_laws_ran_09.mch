MACHINE Equality_laws_ran_09
SETS ss;tt
CONSTANTS rr,vv
PROPERTIES rr : ss <-> tt & vv <: tt
ASSERTIONS ran(rr |>> vv) = ran(rr) - vv
END
