MACHINE Inclusion_laws_19
SETS ss;tt;uu
CONSTANTS pp,qq,rr
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & rr : tt <-> uu
ASSERTIONS ((pp/\qq);rr) <: ((pp;rr)/\(qq;rr))
END
