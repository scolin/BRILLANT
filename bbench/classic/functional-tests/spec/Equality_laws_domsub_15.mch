MACHINE Equality_laws_domsub_15
SETS ss;tt
CONSTANTS pp,qq,uu
PROPERTIES uu <: ss & pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS uu <<| (pp - qq) = (uu <<| pp) - qq
END
