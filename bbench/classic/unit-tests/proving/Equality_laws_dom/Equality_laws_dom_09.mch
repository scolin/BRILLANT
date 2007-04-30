MACHINE Equality_laws_dom_09
SETS s;t
CONSTANTS f,v
PROPERTIES f : s +-> t & v <: t
ASSERTIONS dom(f |>> v) = (dom(f) - f~[v])
END
