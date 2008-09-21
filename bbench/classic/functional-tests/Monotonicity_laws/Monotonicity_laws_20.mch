MACHINE Monotonicity_laws_20
SETS Typing_set
CONSTANTS ss,tt,uu,vv
PROPERTIES
  ss <: Typing_set
& tt <: Typing_set
& uu <: Typing_set
& vv <: Typing_set
ASSERTIONS (uu <: ss & vv <: tt) => (prj2(uu,vv) <: prj2(ss,tt))
END
