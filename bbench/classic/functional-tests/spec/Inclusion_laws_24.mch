MACHINE Inclusion_laws_24
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS (dom(pp) - dom(qq)) <: (dom(pp - qq))
END
