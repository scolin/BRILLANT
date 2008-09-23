
Require Export Bderived_constructs.

Open Scope eB_scope.

Axiom absorption_1: forall (U: Type) (a b: Ensemble U), (a ∩ (a ∪ b)) = a.
Axiom absorption_2: forall (U: Type) (a b: Ensemble U), (a ∪ (a ∩ b)) = a.
Axiom absorption_3: forall (U: Type) (a: Ensemble U), (∅ ∩ a) = ∅.
Axiom absorption_4: forall (U: Type) (s a: Ensemble U), Included a s -> (s ∪ a) = s.
Axiom absorption_5: forall (U: Type) (a: Ensemble U), (∅ ∖ a) = ∅.
Axiom absorption_6: forall (U: Type) (a: Ensemble U), (a ∖ ∅) = a.
Axiom associativity_1: forall (U: Type) (a b c: Ensemble U), ((a ∪ b) ∪ c) = (a ∪ (b ∪ c)).
Axiom associativity_2: forall (U: Type) (a b c: Ensemble U), ((a ∩ b) ∩ c) = (a ∩ (b ∩ c)).
Axiom commutativity_1: forall (U: Type) (a b: Ensemble U), (a ∪ b) = (b ∪ a).
Axiom commutativity_2: forall (U: Type) (a b: Ensemble U), (a ∩ b) = (b ∩ a).
Axiom de_Morgan_1: forall (U: Type) (s a b: Ensemble U), (s ∖ (a ∪ b)) = ((s ∖ a) ∩ (s ∖ b)).
Axiom de_Morgan_2: forall (U: Type) (s a b: Ensemble U), (s ∖ (a ∩ b)) = ((s ∖ a) ∪ (s ∖ b)).
Axiom distributivity_1: forall (U: Type) (a b c: Ensemble U), (a ∩ (b ∪ c)) = ((a ∩ b) ∪ (a ∩ c)).
Axiom distributivity_2: forall (U: Type) (a b c: Ensemble U), (a ∪ (b ∩ c)) = ((a ∪ b) ∩ (a ∪ c)).
Axiom distributivity_3: forall (U: Type) (a b c: Ensemble U), (a ∖ (b ∪ c)) = ((a ∖ b) ∩ (a ∖ c)).
Axiom distributivity_4: forall (U: Type) (a b c: Ensemble U), (a ∖ (b ∩ c)) = ((a ∖ b) ∪ (a ∖ c)).
Axiom distributivity_5: forall (U: Type) (a b c: Ensemble U), (a ∖ (b ∖ c)) = ((a ∖ b) ∪ (a ∩ c)).
Axiom distributivity_6: forall (U: Type) (a b c: Ensemble U), ((a ∪ b) ∖ c) = ((a ∖ c) ∪ (b ∖ c)).
Axiom distributivity_7: forall (U: Type) (a b c: Ensemble U), ((a ∩ b) ∖ c) = ((a ∖ c) ∩ b).
Axiom distributivity_8: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), ((a ∪ b) × t) = ((a × t) ∪ (b × t)).
Axiom distributivity_9: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), ((a ∩ b) × t) = ((a × t) ∩ (b × t)).
Axiom distributivity_10: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), ((a ∖ b) × t) = ((a × t) ∖ (b × t)).
Axiom distributivity_11: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), (t × (a ∪ b)) = ((t × a) ∪ (t × b)).
Axiom distributivity_12: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), (t × (a ∩ b)) = ((t × a) ∩ (t × b)).
Axiom distributivity_13: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), (t × (a ∖ b)) = ((t × a) ∖ (t × b)).
Axiom double_complementation_1: forall (U: Type) (s a: Ensemble U), Included a s -> a = (s ∖ (s ∖ a)).
Axiom empty_set_1: forall (U: Type) (s: Ensemble U), (s ∖ s) = ∅.
Axiom excluded_middle_1: forall (U: Type) (s a: Ensemble U), Included a s -> (a ∪ (s ∖ a)) = s.
Axiom excluded_middle_2: forall (U: Type) (s a: Ensemble U), Included a s -> (a ∩ (s ∖ a)) = ∅.
Axiom idempotence_1: forall (U: Type) (a: Ensemble U), (a ∪ a) = a.
Axiom idempotence_2: forall (U: Type) (a: Ensemble U), (a ∩ a) = a.
Axiom inclusion_1: forall (U: Type) (a b: Ensemble U), a ⊆ (a ∪ b).
Axiom inclusion_2: forall (U: Type) (a b: Ensemble U), (a ∩ b) ⊆ a.
Axiom inclusion_3: forall (U: Type) (s a b c: Ensemble U), Included a s -> Included b s -> Included c s -> ((a ∩ b) ⊆ c) ⇔ (a ⊆ ((s ∖ b) ∪ c)).
Axiom monotonicity_1: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((a ∩ b) ⊆ (a ∩ c)).
Axiom monotonicity_2: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((a ∪ b) ⊆ (a ∪ c)).
Axiom monotonicity_3: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((b ∖ a) ⊆ (c ∖ a)).
Axiom monotonicity_4: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((a ∖ c) ⊆ (a ∖ b)).
Axiom monotonicity_5: forall (U: Type) (s b c: Ensemble U), (b ⊆ c) ⇒ ((s ∖ c) ⊆ (s ∖ b)).
Axiom neutral_element_1: forall (U: Type) (a: Ensemble U), (a ∪ ∅) = a.
Axiom neutral_element_2: forall (U: Type) (s a: Ensemble U), Included a s -> (a ∩ s) = a.

Close Scope eB_scope.
