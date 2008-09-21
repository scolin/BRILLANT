MACHINE Inclusion_laws_17
SETS ss;tt;uu
CONSTANTS rr,pp,qq
PROPERTIES rr: ss <-> tt & rr : tt <-> uu & qq : tt <-> uu
ASSERTIONS (rr;(pp/\qq)) <: ((rr;pp)/\(rr;qq))
END
