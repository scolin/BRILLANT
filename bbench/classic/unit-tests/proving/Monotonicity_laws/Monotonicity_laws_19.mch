MACHINE Monotonicity_laws_19
SETS Typing_set
CONSTANTS s,t,u,v
PROPERTIES
  s <: Typing_set
& t <: Typing_set
& u <: Typing_set
& v <: Typing_set
(u <: s & v <: t)
ASSERTIONS (u <: s & v <: t) => (prj1(u,v) <: prj1(s,t))
END
