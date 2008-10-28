MACHINE Equality_laws_domsub_11
SETS ss;tt;zz
CONSTANTS pp,qq,uu,vv
PROPERTIES uu <: tt & vv <: zz & pp : ss <-> tt & qq : ss <-> zz
ASSERTIONS (pp |>> uu) >< (qq |>> vv) <: (pp >< qq) |>> (uu*vv)
END
