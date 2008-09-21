MACHINE Membership_laws_18
SETS ss;tt;uu
CONSTANTS rr
PROPERTIES uu <: ss & rr : ss <-> tt
ASSERTIONS (uu <<| rr) : (ss - uu) <-> tt
END
