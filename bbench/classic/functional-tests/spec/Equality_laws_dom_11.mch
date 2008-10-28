MACHINE Equality_laws_dom_11
SETS ss;tt;uu
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> uu
ASSERTIONS dom(pp >< qq) = dom(pp) /\ dom(qq)
END
