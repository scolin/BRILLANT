MACHINE Equality_laws_domsub_16
SETS s;t
CONSTANTS u,x,y
PROPERTIES u <: s & x : s & y : t & x /: u
ASSERTIONS u <<| {x|->y} = {x|->y}
END
