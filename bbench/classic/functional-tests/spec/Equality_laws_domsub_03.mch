MACHINE Equality_laws_domsub_03
SETS ss;tt
CONSTANTS pp,rr,uu
PROPERTIES uu <: ss & rr : ss <-> tt & pp : tt <-> uu
ASSERTIONS uu <<| (rr;pp) = ((uu <<| rr);pp)
END
