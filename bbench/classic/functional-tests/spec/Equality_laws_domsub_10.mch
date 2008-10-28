MACHINE Equality_laws_domsub_10
SETS ss;tt;vv
CONSTANTS pp,qq,uu
PROPERTIES uu <: ss & pp : ss <-> tt & qq : ss <-> vv
ASSERTIONS (uu <<| pp) >< (uu <<| qq) = uu <<| (pp >< qq)
END
