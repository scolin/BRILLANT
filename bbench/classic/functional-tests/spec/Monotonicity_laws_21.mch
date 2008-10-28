MACHINE Monotonicity_laws_21
SETS ss;tt;uu;vv
CONSTANTS hh,kk,pp,qq
PROPERTIES
  hh : ss <-> tt & kk : uu <-> vv
& pp : ss <-> tt & qq : uu <-> vv
ASSERTIONS (pp <: hh & qq <: kk) => ((pp||qq) <: (hh||kk))
END
