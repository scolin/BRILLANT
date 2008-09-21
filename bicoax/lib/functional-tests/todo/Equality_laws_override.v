Require Import eBnotations.

Axiom Equality_laws_override_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (r: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (s ↔ t) ) ⇒(p ⥷ (q ⥷ r) = (p ⥷ q) ⥷ r).
Axiom Equality_laws_override_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ domain(q) ◁ p = domain(p) ◁ q) ⇒(p ⥷ q = p ∪ q).
Axiom Equality_laws_override_03: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(∅ ⥷ r = r).
Axiom Equality_laws_override_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(r ⥷ ∅ = r).
Axiom Equality_laws_override_05: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X) (v: Ensemble X),
(x ∈ (s ∧ v) ⊆ t ∧ y ∈ t) ⇒(((Singleton (x))×v) ⥷ (Singleton (x↦y)) = (Singleton (x↦y))).
Axiom Equality_laws_override_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ y ∈ t ∧ x ∈ s) ⇒((u × (Singleton (y))) ⥷ (Singleton (x↦y)) = (u ∪ (Singleton (x))) × (Singleton (y))).
