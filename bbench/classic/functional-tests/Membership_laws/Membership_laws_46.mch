MACHINE Membership_laws_46
SETS s;t
CONSTANTS f,g
PROPERTIES f : s >+> t & g : s >+> t & (dom(g)<| f) = (dom(f)<| g) & (f |> ran(g)) = (g |> ran(f))
ASSERTIONS (f \/ g) : s >+> t
END
