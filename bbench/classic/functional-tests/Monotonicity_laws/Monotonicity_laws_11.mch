MACHINE Monotonicity_laws_11
SETS Typing_set
CONSTANTS ss,uu
PROPERTIES ss <: Typing_set & uu <: Typing_set
ASSERTIONS (uu <: ss) => id(uu) <: id(ss))
END
