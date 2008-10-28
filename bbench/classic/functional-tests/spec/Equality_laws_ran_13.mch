MACHINE Equality_laws_ran_13
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS ran(pp \/ qq) = ran(pp) \/ ran(qq)
END
