MACHINE Equality_laws_compose_03
SETS ss;tt;uu;vv
CONSTANTS pp,qq,rr
PROPERTIES rr : ss <-> tt & pp : tt <-> uu & rr : uu <-> vv
ASSERTIONS (rr;(pp;qq)) = ((rr;pp);qq)
END
