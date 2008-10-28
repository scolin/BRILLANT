MACHINE Inclusion_laws_23
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS (dom(pp /\ qq)) <: (dom(pp) /\ dom(qq))
END
