MACHINE Inclusion_laws_20
SETS ss;tt;uu
CONSTANTS pp,qq,rr
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & rr : tt <-> uu
ASSERTIONS ((pp;rr) - (qq;rr)) <: ((pp - qq);rr)
END
