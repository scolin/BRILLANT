MACHINE Equality_laws_funct_07
SETS ss;tt
CONSTANTS ff,vv,xx
PROPERTIES ff : ss +-> tt & vv <: tt & xx : dom(ff) - ff~[vv]
ASSERTIONS (ff |>> vv)(xx) = ff(xx)
END
