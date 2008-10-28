MACHINE Equality_laws_funct_06
SETS ss;tt
CONSTANTS ff,uu,xx
PROPERTIES uu <: ss & ff : ss +-> tt & xx : dom(ff)-uu
ASSERTIONS (uu <<| ff)(xx) = ff(xx)
END
