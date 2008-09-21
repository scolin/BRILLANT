MACHINE Inclusion_laws_26
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS (ran(pp) - ran(qq)) <: (ran(pp - qq))
END
