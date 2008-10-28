MACHINE Equality_laws_override_05
SETS ss;tt
CONSTANTS xx,yy,vv
PROPERTIES xx : ss & vv <: tt & yy : tt
ASSERTIONS ({xx}*vv) <+ {xx|->yy} = {xx|->yy}
END
