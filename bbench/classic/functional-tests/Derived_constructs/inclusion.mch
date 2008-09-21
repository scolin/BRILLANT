MACHINE inclusion
SEES Derived_constructs
ASSERTIONS
  aa <: (aa \/ bb)
& (aa /\ bb) <: aa
& ((aa /\ bb) <: cc) <=> (aa <: ((ss - bb) \/ cc))
END
