MACHINE distributivity
SEES Derived_constructs
ASSERTIONS
  (a /\ (b \/ c)) = ((a /\ b) \/ (a /\ c))
& (a \/ (b /\ c)) = ((a \/ b) /\ (a \/ c))
& (a - (b \/ c)) = ((a - b) /\ (a - c))
& (a - (b /\ c)) = ((a - b) \/ (a - c))
& (a - (b - c)) = ((a - b) \/ (a /\ c))
& ((a \/ b) - c) = ((a - c) \/ (b - c))
& ((a /\ b) - c) = ((a - c) /\ b)
& ((a \/ b) * t) = ((a * t) \/ (b * t))
& ((a /\ b) * t) = ((a * t) /\ (b * t))
& ((a - b) * t) = ((a * t) - (b * t))
& (t * (a \/ b)) = ((t * a) \/ (t * b))
& (t * (a /\ b)) = ((t * a) /\ (t * b))
& (t * (a - b)) = ((t * a) - (t * b))
END
