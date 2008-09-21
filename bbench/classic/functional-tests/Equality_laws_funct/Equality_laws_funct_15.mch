MACHINE Equality_laws_funct_15
SETS ss;tt
CONSTANTS ff,gg,xx
PROPERTIES ff : ss +-> tt & gg : ss <-> tt  & xx : dom(ff-gg)
ASSERTIONS (ff - gg)(xx) = ff(xx)
END
