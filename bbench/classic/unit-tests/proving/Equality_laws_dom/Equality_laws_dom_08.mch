MACHINE Equality_laws_dom_08
SETS s;t
CONSTANTS u,r
PROPERTIES u <: s & r : s <-> t
ASSERTIONS dom(u <<| r) = (dom(r) - u)
END
