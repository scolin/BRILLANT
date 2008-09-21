MACHINE Equality_laws_funct_08
SETS ss;tt
CONSTANTS ff,gg,xx
PROPERTIES ff : ss +-> tt & gg : ss +-> tt  & xx : dom(ff)-dom(gg)
ASSERTIONS (ff <+ gg)(xx) = ff(xx)
END
