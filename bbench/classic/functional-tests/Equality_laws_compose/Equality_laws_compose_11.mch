MACHINE Equality_laws_compose_11
SETS ss;tt;uu
CONSTANTS rr,pp,qq
PROPERTIES rr : ss <-> tt & pp : tt <-> uu & qq : tt <-> uu
ASSERTIONS (rr;(pp \/ qq)) = (rr;pp) \/ (rr;qq) 
END
