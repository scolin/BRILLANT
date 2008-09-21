MACHINE Equality_laws_override_06
SETS ss;tt
CONSTANTS xx,yy,uu
PROPERTIES uu <: ss & yy : tt & xx : ss
ASSERTIONS (uu * {yy}) <+ {xx|->yy} = (uu \/ {xx}) * {yy}
END
