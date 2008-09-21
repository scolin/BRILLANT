MACHINE Membership_laws_45
SETS ss;tt
CONSTANTS ff,gg
PROPERTIES ff : ss +-> tt & gg : ss +-> tt & (dom(gg)<| ff) = (dom(ff)<| gg)
ASSERTIONS (ff \/ gg) : ss +-> tt
END
