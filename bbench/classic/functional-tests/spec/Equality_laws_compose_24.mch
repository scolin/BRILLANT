MACHINE Equality_laws_compose_24
SETS ss;tt;uu
CONSTANTS pp,qq,rr
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & rr : tt <-> uu & ran(qq) <: dom(rr)
ASSERTIONS ((pp <+ qq);rr) = (pp;rr) <+ (qq;rr)
END
