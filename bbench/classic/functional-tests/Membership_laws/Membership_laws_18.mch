MACHINE Membership_laws_18
SETS s;t;u
CONSTANTS r
PROPERTIES u <: s & r : s <-> t
ASSERTIONS (u <<| r) : (s - u) <-> t
END
