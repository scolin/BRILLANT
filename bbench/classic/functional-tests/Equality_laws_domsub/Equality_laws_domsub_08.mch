MACHINE Equality_laws_domsub_08
SETS s;t
CONSTANTS u,w,r
PROPERTIES u <: s & r : s <-> t & w <: t
ASSERTIONS u <<| (r |>> w) = (u <<| r) |>> w
END
