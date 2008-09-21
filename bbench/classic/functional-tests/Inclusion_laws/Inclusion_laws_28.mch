MACHINE Inclusion_laws_28
SETS ss;tt
CONSTANTS uu,pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & uu <: ss
ASSERTIONS (pp[uu] - qq[uu]) <: ((pp - qq)[uu])
END
