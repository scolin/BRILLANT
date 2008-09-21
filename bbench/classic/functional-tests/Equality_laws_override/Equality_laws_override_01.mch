MACHINE Equality_laws_override_01
SETS ss;tt
CONSTANTS pp,qq,rr
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & rr : ss <-> tt 
ASSERTIONS pp <+ (qq <+ rr) = (pp <+ qq) <+ rr
END
