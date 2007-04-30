MACHINE Equality_laws_domsub_20
SETS s;t
CONSTANTS r,u,v
PROPERTIES u <: s & v <: s & r : s <-> t 
ASSERTIONS (u \/ v) <<| r = (u <<| r) /\ (v <<| r)
END
