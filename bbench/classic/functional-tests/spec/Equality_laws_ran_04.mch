MACHINE Equality_laws_ran_04
SETS ss;tt;uu
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : tt <-> uu & dom(qq) <: ran(pp)
ASSERTIONS ran(pp;qq) = ran(qq)
END
