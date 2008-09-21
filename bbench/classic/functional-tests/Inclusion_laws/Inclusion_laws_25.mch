MACHINE Inclusion_laws_25
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS (ran(pp /\ qq)) <: (ran(pp) /\ ran(qq))
END
