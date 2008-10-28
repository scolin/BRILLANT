MACHINE Monotonicity_laws_19
SETS Typing_set
CONSTANTS ss,tt,uu,vv
PROPERTIES
  ss <: Typing_set
& tt <: Typing_set
& uu <: Typing_set
& vv <: Typing_set
ASSERTIONS ((uu <: ss & vv <: tt) => (prj1(uu,vv) <: prj1(ss,tt)))
END
