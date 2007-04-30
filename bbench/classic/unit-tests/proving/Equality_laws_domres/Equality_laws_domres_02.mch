MACHINE Equality_laws_domres_02
SETS s;t
CONSTANTS u,r
PROPERTIES u <: s & r : s <-> t & r~ : t +-> s
ASSERTIONS u <| r = r |> r[u]
END
