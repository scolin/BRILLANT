MACHINE Equality_laws_compose_23
SETS ss;tt;uu
CONSTANTS pp,rr,vv
PROPERTIES pp : ss <-> tt & vv <: tt & rr : tt <-> uu 
ASSERTIONS ((pp |>> vv);rr) = (pp;(vv <<| rr))
END
