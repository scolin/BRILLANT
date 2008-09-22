MACHINE Monotonicity_laws_07
SETS ss;tt
CONSTANTS rr,pp
PROPERTIES pp : ss <-> tt & rr : ss <-> tt
ASSERTIONS (rr <: pp) => (rr~ <: pp~)
END
