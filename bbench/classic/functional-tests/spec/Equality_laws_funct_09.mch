MACHINE Equality_laws_funct_09
SETS ss;tt
CONSTANTS ff,gg,xx
PROPERTIES ff : ss +-> tt & gg : ss +-> tt  & xx : dom(gg)
ASSERTIONS (ff <+ gg)(xx) = gg(xx)
END
