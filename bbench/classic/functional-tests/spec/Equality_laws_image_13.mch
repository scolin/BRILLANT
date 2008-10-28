MACHINE Equality_laws_image_13
SETS ss;tt
CONSTANTS pp,qq,uu
PROPERTIES pp : ss <-> tt & qq : ss <-> tt & pp~ : tt +-> ss & qq~ : tt +-> ss & uu <: ss & (pp |> ran(qq)) = (qq |> ran(pp))
ASSERTIONS (pp /\ qq)[uu] = pp[uu] /\ qq[uu]
END
