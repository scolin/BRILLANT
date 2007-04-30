MACHINE monotonicity
SEES Derived_constructs
ASSERTIONS
  (b <: c) => ((a /\ b) <: (a /\ c))
& (b <: c) => ((a \/ b) <: (a \/ c))
& (b <: c) => ((b - a) <: (c - a))
& (b <: c) => ((a - c) <: (a - b))
& (b <: c) => ((s - c) <: (s - b))
END
