MACHINE Equality_laws_override_02
SETS ss;tt
CONSTANTS pp,qq
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & dom(qq) <| pp = dom(pp) <| qq
ASSERTIONS pp <+ qq = pp \/ qq
END
