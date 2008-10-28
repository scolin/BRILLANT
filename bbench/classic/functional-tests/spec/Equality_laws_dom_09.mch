MACHINE Equality_laws_dom_09
SETS ss;tt
CONSTANTS ff,vv
PROPERTIES ff : ss +-> tt & vv <: tt
ASSERTIONS dom(ff |>> vv) = (dom(ff) - ff~[vv])
END
