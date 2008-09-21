Require Import eBnotations.

Axiom Equality_laws_domres_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ domain(r) ⊆ u) ⇒(u ◁ r = r).
Axiom Equality_laws_domres_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s)) ⇒(u ◁ r = r ▷ r[u]).
Axiom Equality_laws_domres_03: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (r: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ p ∈ (t ↔ u)) ⇒(u ◁ (r;p) = (u ◁ r);p).
Axiom Equality_laws_domres_04: forall (U V W: Type)(s: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s) ⇒(u ◁ id(v) = id(u ∩ v)).
Axiom Equality_laws_domres_05: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t)) ⇒(u ◁ ( v ◁ r) = (u ∩ v) ◁ r).
Axiom Equality_laws_domres_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (w: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ w ⊆ t) ⇒(u ◁ (r ▷ w) = (u ◁ r) ▷ w).
Axiom Equality_laws_domres_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t)) ⇒(u ◁ ( v ⩤ r) = (u ∖ v) ◁ r).
Axiom Equality_laws_domres_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (w: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ w ⊆ t) ⇒(u ◁ (r ⩥ w) = (u ◁ r) ⩥ w).
Axiom Equality_laws_domres_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ◁ (p ⥷ q) = (u ◁ p) ⥷ (u ◁ q)).
Axiom Equality_laws_domres_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ v)) ⇒(u ◁ (p ⊗ q) = (u ◁ p) ⊗ (u ◁ q)).
Axiom Equality_laws_domres_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (w: Ensemble X) (z: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ t ∧ p ∈ (s ↔ w) ∧ q ∈ t ↔ z) ⇒((u×v) ◁ (p ∥ q) = ((u ◁ p) ∥ (v ◁ q))).
Axiom Equality_laws_domres_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ◁ (p ∪ q) = (u ◁ p) ∪ (u ◁ q)).
Axiom Equality_laws_domres_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ◁ (p ∩ q) = (u ◁ p) ∩ (u ◁ q)).
Axiom Equality_laws_domres_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ◁ (p ∖ q) = (u ◁ p) ∖ q).
Axiom Equality_laws_domres_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (x: Ensemble X) (y: Ensemble X),
(u ⊆ s ∧ x ∈ s ∧ y ∈ t ∧ x ∈ u) ⇒(u ◁ (Singleton (x↦y)) = (Singleton (x↦y))).
Axiom Equality_laws_domres_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (x: Ensemble X) (y: Ensemble X),
(u ⊆ s ∧ x ∈ s ∧ y ∈ t ∧ x /∈ u) ⇒(u ◁ (Singleton (x↦y)) = ∅).
Axiom Equality_laws_domres_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ domain(r)∩u = ∅) ⇒(u ◁ r = ∅).
Axiom Equality_laws_domres_18: forall (U V W: Type)(s: Ensemble X),(t: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s) ⇒(u ◁ (v×t) = (u∩v) × t).
Axiom Equality_laws_domres_19: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((u ∪ v) ◁ r = (u ◁ r) ∪ (v ◁ r)).
Axiom Equality_laws_domres_20: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((u ∩ v) ◁ r = (u ◁ r) ∩ (v ◁ r)).
Axiom Equality_laws_domres_21: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((u ∖ v) ◁ r = (u ◁ r) ∖ (v ◁ r)).
Axiom Equality_laws_domres_22: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(domain(r) ◁ r = r).
Axiom Equality_laws_domres_23: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (v: Ensemble X),
(f ∈ (s ⇸ t) ∧ v ⊆ t) ⇒(f∼[v] ◁ f = f ▷ v).
Axiom Equality_laws_domres_24: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (x: Ensemble X),
(x ∈ s ∧ r ∈ (s ↔ t) ) ⇒((Singleton (x)) ◁ r = (Singleton (x)) × r[(Singleton (x))]).
Axiom Equality_laws_domres_25: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(∅ ◁ r = ∅).
