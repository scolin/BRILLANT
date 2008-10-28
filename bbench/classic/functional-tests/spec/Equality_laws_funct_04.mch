MACHINE Equality_laws_funct_04
SETS ss;tt
CONSTANTS ff,uu,xx
PROPERTIES uu <: ss & ff : ss +-> tt & xx : uu /\ dom(ff)
ASSERTIONS (uu <| ff)(xx) = ff(xx)
END
