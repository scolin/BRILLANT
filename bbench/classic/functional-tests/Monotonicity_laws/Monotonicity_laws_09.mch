MACHINE Monotonicity_laws_09
SETS ss;tt
CONSTANTS rr,pp
PROPERTIES pp : ss <-> tt & rr : ss <-> tt
ASSERTIONS (rr <: pp) => (ran(rr) <: ran(pp))
END
