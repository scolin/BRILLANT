Require Import eBnotations.

Axiom Equality_laws_ran_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X),
(f ∈ (s ⤀ t)) ⇒(range(f) = s).
Axiom Equality_laws_ran_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(range(r∼) = domain(r)).
Axiom Equality_laws_ran_03: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒(range(p;q) = q[range(p)]).
Axiom Equality_laws_ran_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u) ∧ domain(q) ⊆ range(p)) ⇒(range(p;q) = range(q)).
Axiom Equality_laws_ran_05: forall (U V W: Type)(s: Ensemble X),
() ⇒(range(id(s)) = s).
Axiom Equality_laws_ran_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒(range(u ◁ r) = r[u]).
Axiom Equality_laws_ran_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒(range(r ▷ v) = range(r) ∩ v).
Axiom Equality_laws_ran_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s)) ⇒(range(u ⩤ r) = range(r) ∖ r[u]).
Axiom Equality_laws_ran_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒(range(r ⩥ v) = range(r) ∖ v).
Axiom Equality_laws_ran_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(range(p ⥷ q) = range(domain(q) ⩤ p) ∪ range(q)).
Axiom Equality_laws_ran_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ u)) ⇒(range(p ⊗ q) = p∼ ; q).
Axiom Equality_laws_ran_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒(range(p ∥ q) = range(p) × range(q)).
Axiom Equality_laws_ran_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(range(p ∪ q) = range(p) ∪ range(q)).
Axiom Equality_laws_ran_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q ∈ (t ⇸ s) ∧ q ▷ range(p) = p ▷ range(q)) ⇒(range(p ∩ q) = range(p) ∩ range(q)).
Axiom Equality_laws_ran_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q ∈ (t ⇸ s) ∧ q ▷ range(p) = p ▷ range(q)) ⇒(range(f ∖ g) = range(f) ∖ range(g)).
Axiom Equality_laws_ran_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒(range((Singleton (x ↦ y))) = (Singleton (y))).
Axiom Equality_laws_ran_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ∧ r = ∅) ⇒(range(r) = ∅).
Axiom Equality_laws_ran_18: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X),
(s /= ∅) ⇒(range(s × t) = t).
