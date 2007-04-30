MACHINE Equality_laws_dom_06
SETS s;t
CONSTANTS u,r
PROPERTIES u <: s & r : s <-> t
ASSERTIONS dom(u <| r) = (u /\ dom(r))
END
