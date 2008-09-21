MACHINE Equality_laws_funct_10
SETS ss;tt;uu
CONSTANTS ff,gg,xx
PROPERTIES ff : ss +-> tt & gg : ss +-> uu  & xx : dom(ff) /\ dom(gg)
ASSERTIONS (ff >< gg)(xx) = ff(xx) |-> gg(xx)
END
