MACHINE Membership_laws_46
SETS ss;tt
CONSTANTS ff,gg
PROPERTIES ff : ss >+> tt & gg : ss >+> tt & (dom(gg)<| ff) = (dom(ff)<| gg) & (ff |> ran(gg)) = (gg |> ran(ff))
ASSERTIONS (ff \/ gg) : ss >+> tt
END
