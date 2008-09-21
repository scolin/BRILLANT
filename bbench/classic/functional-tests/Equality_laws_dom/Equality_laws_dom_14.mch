MACHINE Equality_laws_dom_14
SETS ss;tt
CONSTANTS ff,gg
PROPERTIES ff : ss +-> tt & gg : ss +-> tt & dom(ff) <| gg = dom(gg) <| ff
ASSERTIONS dom(ff /\ gg) = dom(ff) /\ dom(gg)
END
