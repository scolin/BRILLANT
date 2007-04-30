MACHINE Equality_laws_override_05
SETS s;t
CONSTANTS x,y,v
PROPERTIES x : s & v <: t & y : t
ASSERTIONS ({x}*v) <+ {x|->y} = {x|->y}
END
