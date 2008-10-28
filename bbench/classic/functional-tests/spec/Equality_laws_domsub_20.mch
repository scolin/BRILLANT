MACHINE Equality_laws_domsub_20
SETS ss;tt
CONSTANTS rr,uu,vv
PROPERTIES uu <: ss & vv <: ss & rr : ss <-> tt 
ASSERTIONS (uu \/ vv) <<| rr = (uu <<| rr) /\ (vv <<| rr)
END
