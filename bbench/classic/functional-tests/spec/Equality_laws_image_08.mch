MACHINE Equality_laws_image_08
SETS ss;tt
CONSTANTS pp,qq,uu
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & uu <: ss 
ASSERTIONS (pp <+ qq)[uu] = (dom(qq)<<|pp)[uu] \/ qq[uu]
END
