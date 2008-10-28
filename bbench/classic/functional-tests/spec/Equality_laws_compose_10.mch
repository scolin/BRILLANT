MACHINE Equality_laws_compose_10
SETS ss;tt;uu
CONSTANTS ff,pp,qq
PROPERTIES ff : ss +-> tt & pp : tt <-> uu & qq : tt <-> uu
ASSERTIONS (ff;(pp <+ qq)) = (ff;pp) <+ (ff;qq) 
END
