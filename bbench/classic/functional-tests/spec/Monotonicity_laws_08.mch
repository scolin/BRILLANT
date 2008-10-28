MACHINE Monotonicity_laws_08
SETS ss;tt
CONSTANTS rr,pp
PROPERTIES pp : ss <-> tt & rr : ss <-> tt
ASSERTIONS (rr <: pp) => (dom(rr) <: dom(pp))
END
