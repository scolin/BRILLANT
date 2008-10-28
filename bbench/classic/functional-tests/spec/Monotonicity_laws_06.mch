MACHINE Monotonicity_laws_06
SETS Typing_set
CONSTANTS ss,tt,uu
PROPERTIES 
  ss <: Typing_set
& tt <: Typing_set
& uu <: Typing_set
ASSERTIONS (uu <: ss) => (uu +->> tt <: ss +->> tt)
END
