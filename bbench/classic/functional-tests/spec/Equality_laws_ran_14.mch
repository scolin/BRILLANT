MACHINE Equality_laws_ran_14
    SETS ss;tt
CONSTANTS 
    pp,qq
PROPERTIES 
    pp : ss +-> tt  
  & pp~ : tt +-> ss 
  & qq : ss +-> tt 
  & qq~ : tt +-> ss 
  & qq |> ran(pp) = pp |> ran(qq)
ASSERTIONS 
    ran(pp /\ qq) = ran(pp) /\ ran(qq)
END
