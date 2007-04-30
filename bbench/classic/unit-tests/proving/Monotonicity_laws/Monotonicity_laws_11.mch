MACHINE Monotonicity_laws_11
SETS Typing_set
CONSTANTS s,u
PROPERTIES s <: Typing_set & u <: Typing_set
ASSERTIONS (u <: s) => id(u) <: id(s))
END
