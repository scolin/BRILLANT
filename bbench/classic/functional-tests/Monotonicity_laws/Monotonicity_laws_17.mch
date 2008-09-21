MACHINE Monotonicity_laws_17
SETS ss;tt
CONSTANTS hh,qq,pp
PROPERTIES
  hh : ss <-> tt & qq : ss <-> tt
& pp : ss <-> tt
ASSERTIONS (pp <: hh) => ((pp<+qq) <: (hh<+qq))
END
