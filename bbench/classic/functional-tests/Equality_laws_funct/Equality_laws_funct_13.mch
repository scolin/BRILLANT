MACHINE Equality_laws_funct_13
SETS ss;tt;uu,vv
CONSTANTS ff,gg,xx,yy
PROPERTIES ff : ss +-> tt & gg : uu +-> vv  & xx : dom(ff) & yy : dom(gg)
ASSERTIONS (ff || gg)(xx,yy) = ff(xx) |-> gg(yy)
END
