MACHINE Membership_laws_23
SETS ss;tt
CONSTANTS ff,gg
PROPERTIES ff : ss >+> tt & gg : ss >+> tt &  ran(gg) /\ ran(dom(gg)<<|ff) = {}
ASSERTIONS (ff<+gg) : ss >+> tt
END
