MACHINE Equality_laws_ran_12
SETS ss;tt;uu;vv
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : uu <-> vv
ASSERTIONS ran(pp || qq) = ran(pp) * ran(qq)
END
