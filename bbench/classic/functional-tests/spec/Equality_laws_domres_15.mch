MACHINE Equality_laws_domres_15
SETS ss;tt
CONSTANTS uu,xx,yy
PROPERTIES uu <: ss & xx : ss & yy : tt & xx : uu
ASSERTIONS uu <| {xx|->yy} = {xx|->yy}
END
