MACHINE Equality_laws_ran_10
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS ran(pp <+ qq) = ran(dom(qq) <<| pp) \/ ran(qq)
END
