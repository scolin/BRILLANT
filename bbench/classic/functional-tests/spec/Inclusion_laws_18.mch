MACHINE Inclusion_laws_18
SETS ss;tt;uu
CONSTANTS rr,pp,qq
PROPERTIES rr: ss <-> tt & pp : tt <-> uu & qq : tt <-> uu
ASSERTIONS ((rr;pp) - (rr;qq)) <: (rr;(pp - qq))
END
