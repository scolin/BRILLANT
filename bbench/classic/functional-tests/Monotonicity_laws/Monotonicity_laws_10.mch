MACHINE Monotonicity_laws_10
SETS ss;tt;uu
CONSTANTS pp,qq,hh,kk
PROPERTIES  
  hh : ss <-> tt & kk : tt <-> uu
& pp : ss <-> tt & qq : tt <-> uu
ASSERTIONS (pp <: hh & qq <: kk) => ((pp;qq) <: (hh;kk))
END
