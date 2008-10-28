MACHINE Equality_laws_dom_04
SETS ss;tt;uu
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : tt <-> uu & ran(pp) <: dom(qq)
ASSERTIONS dom(pp;qq) = dom(pp)
END
