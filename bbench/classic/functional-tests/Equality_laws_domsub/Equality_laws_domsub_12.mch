MACHINE Equality_laws_domsub_12
SETS ss;tt;ww;zz
CONSTANTS pp,qq,uu,vv
PROPERTIES uu <: ss & vv <: tt & pp : ss <-> ww & qq : tt <-> zz
ASSERTIONS ((uu <<| pp) || (vv <<| qq)) <: (uu*vv) <<| (pp || qq)
END
