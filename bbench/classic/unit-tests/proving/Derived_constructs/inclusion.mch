MACHINE inclusion
SEES Derived_constructs
ASSERTIONS
  a <: (a \/ b)
& (a /\ b) <: a
& ((a /\ b) <: c) <=> (a <: ((s - b) \/ c))
END
