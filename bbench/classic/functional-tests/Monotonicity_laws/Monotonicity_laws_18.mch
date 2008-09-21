MACHINE Monotonicity_laws_18
SETS ss;tt;uu
CONSTANTS pp,qq,hh,kk
PROPERTIES
  hh : ss <-> tt & kk : ss <-> uu
& pp : ss <-> tt & qq : ss <-> uu
ASSERTIONS (pp <: hh & qq <: kk) => ((pp><qq) <: (hh><kk))
END
