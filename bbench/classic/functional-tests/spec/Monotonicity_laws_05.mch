MACHINE Monotonicity_laws_05
SETS Typing_set
CONSTANTS ss,tt,vv
PROPERTIES 
  ss <: Typing_set
& tt <: Typing_set
& vv <: Typing_set
ASSERTIONS (vv <: tt) => (ss >-> vv <: ss >-> tt)
END
