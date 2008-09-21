MACHINE Inclusion_laws_27
SETS ss;tt
CONSTANTS uu,pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & uu <: ss
ASSERTIONS ((pp /\ qq)[uu]) <: (pp[uu] /\ qq[uu])
END
