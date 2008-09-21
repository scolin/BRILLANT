MACHINE Monotonicity_laws_20
SETS Typing_set
CONSTANTS s,t,u,v
PROPERTIES
  s <: Typing_set
& t <: Typing_set
& u <: Typing_set
& v <: Typing_set
ASSERTIONS (u <: s & v <: t) => (prj2(u,v) <: prj2(s,t))
END
