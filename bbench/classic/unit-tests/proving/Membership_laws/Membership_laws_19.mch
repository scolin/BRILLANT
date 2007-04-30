MACHINE Membership_laws_19
SETS s;t;v
CONSTANTS r
PROPERTIES r : s <-> t & v <: t
ASSERTIONS (r |>> v) : s <-> (t - v)
END
