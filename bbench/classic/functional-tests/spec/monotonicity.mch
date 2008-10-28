MACHINE monotonicity
SEES Derived_constructs
ASSERTIONS
  (bb <: cc) => ((aa /\ bb) <: (aa /\ cc))
& (bb <: cc) => ((aa \/ bb) <: (aa \/ cc))
& (bb <: cc) => ((bb - aa) <: (cc - aa))
& (bb <: cc) => ((aa - cc) <: (aa - bb))
& (bb <: cc) => ((ss - cc) <: (ss - bb))
END
