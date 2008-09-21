MACHINE Equality_laws_compose_09
SETS ss;tt;uu
CONSTANTS rr,pp,ww
PROPERTIES rr : ss <-> tt & pp : tt <-> uu & ww <: uu
ASSERTIONS (rr;(pp |>> ww)) = (rr;pp) |>> ww 
END
