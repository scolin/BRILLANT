MACHINE Equality_laws_domsub_01
SETS ss;tt
CONSTANTS rr,uu
PROPERTIES uu <: ss & rr : ss <-> tt & dom(rr) /\  uu = {}
ASSERTIONS uu <<| rr = rr
END
