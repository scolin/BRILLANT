MACHINE Equality_laws_compose_22
SETS ss;tt
CONSTANTS pp,rr,uu
PROPERTIES uu <: ss & pp : ss <-> tt & rr : tt <-> uu 
ASSERTIONS ((uu <<| pp);rr) = uu <<| (pp;rr)
END
