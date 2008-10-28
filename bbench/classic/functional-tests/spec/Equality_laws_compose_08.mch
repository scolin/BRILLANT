MACHINE Equality_laws_compose_08
SETS ss;tt;uu
CONSTANTS pp,rr,vv
PROPERTIES rr : ss <-> tt & vv <: tt & pp : tt <-> uu 
ASSERTIONS (rr;(vv <<| pp)) = ((rr |>> vv);pp)
END
