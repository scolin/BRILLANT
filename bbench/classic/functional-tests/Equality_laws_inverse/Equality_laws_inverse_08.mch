MACHINE Equality_laws_inverse_08
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt
ASSERTIONS (pp <+ qq)~ = (pp~ |>> dom(qq)) \/ qq~
END
