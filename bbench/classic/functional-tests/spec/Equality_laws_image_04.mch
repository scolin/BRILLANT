MACHINE Equality_laws_image_04
SETS ss;tt
CONSTANTS rr,uu,vv
PROPERTIES uu <: ss & rr : ss <-> tt & vv <: ss
ASSERTIONS (uu <| rr)[vv] = rr[uu /\ vv]
END
