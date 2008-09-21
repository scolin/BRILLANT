MACHINE Equality_laws_funct_02
SETS ss;tt;uu
CONSTANTS pp,qq,xx
PROPERTIES pp : ss +-> tt & qq : tt +-> uu & xx : dom(pp;qq)
ASSERTIONS (pp;qq)(xx) = qq(pp(xx))
END
