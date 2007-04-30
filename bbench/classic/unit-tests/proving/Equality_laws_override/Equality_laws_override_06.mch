MACHINE Equality_laws_override_06
SETS s;t
CONSTANTS x,y,u
PROPERTIES u <: s & y : t & x : s
ASSERTIONS (u * {y}) <+ {x|->y} = (u \/ {x}) * {y}
END
