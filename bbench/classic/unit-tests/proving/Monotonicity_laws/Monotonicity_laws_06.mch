MACHINE Monotonicity_laws_06
SETS Typing_set
CONSTANTS s,t,u,v
PROPERTIES 
  s <: Typing_set
& t <: Typing_set
& u <: Typing_set
& v <: Typing_set
ASSERTIONS (u <: s & v <: t) => (u +->> v <: s +->> t)
END
