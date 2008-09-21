MACHINE distributivity
SEES Derived_constructs
ASSERTIONS
  (aa /\ (bb \/ cc)) = ((aa /\ bb) \/ (aa /\ cc))
& (aa \/ (bb /\ cc)) = ((aa \/ bb) /\ (aa \/ cc))
& (aa - (bb \/ cc)) = ((aa - bb) /\ (aa - cc))
& (aa - (bb /\ cc)) = ((aa - bb) \/ (aa - cc))
& (aa - (bb - cc)) = ((aa - bb) \/ (aa /\ cc))
& ((aa \/ bb) - cc) = ((aa - cc) \/ (bb - cc))
& ((aa /\ bb) - cc) = ((aa - cc) /\ bb)
& ((aa \/ bb) * tt) = ((aa * tt) \/ (bb * tt))
& ((aa /\ bb) * tt) = ((aa * tt) /\ (bb * tt))
& ((aa - bb) * tt) = ((aa * tt) - (bb * tt))
& (tt * (aa \/ bb)) = ((tt * aa) \/ (tt * bb))
& (tt * (aa /\ bb)) = ((tt * aa) /\ (tt * bb))
& (tt * (aa - bb)) = ((tt * aa) - (tt * bb))
END
