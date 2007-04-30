MACHINE Equality_laws_domsub_01
SETS s;t
CONSTANTS r,u
PROPERTIES u <: s & r : s <-> t & dom(r) /\  u = {}
ASSERTIONS u <<| r = r
END
