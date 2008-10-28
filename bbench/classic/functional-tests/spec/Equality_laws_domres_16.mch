MACHINE Equality_laws_domres_16
SETS ss;tt
CONSTANTS uu,xx,yy
PROPERTIES uu <: ss & xx : ss & yy : tt & xx /: uu
ASSERTIONS uu <| {xx|->yy} = {}
END
