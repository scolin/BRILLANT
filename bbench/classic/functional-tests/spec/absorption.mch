MACHINE absorption
SEES Derived_constructs
ASSERTIONS
  (aa /\ (aa \/ bb)) = aa
& (aa \/ (aa /\ bb)) = aa
& ({} /\ aa) = {}
& (ss \/ aa) = ss
& ({} - aa) = {}
& (aa - {}) = aa
END
