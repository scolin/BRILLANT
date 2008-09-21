Require Import eBnotations.

Axiom Equality_laws_dom_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X),
(f ∈ (s → t)) ⇒(domain(f) = s).
Axiom Equality_laws_dom_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(domain(r∼) = range(r)).
Axiom Equality_laws_dom_03: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒(domain(p;q) = p∼[domain(q)]).
Axiom Equality_laws_dom_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u) ∧ range(p) ⊆ domain(q)) ⇒(domain(p;q) = domain(p)).
Axiom Equality_laws_dom_05: forall (U V W: Type)(s: Ensemble X),
() ⇒(domain(id(s)) = s).
Axiom Equality_laws_dom_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒(domain(u ◁ r) = (u ∩ domain(r))).
Axiom Equality_laws_dom_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒(domain(r ▷ v) = r∼[v]).
Axiom Equality_laws_dom_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒(domain(u ⩤ r) = (domain(r) ∖ u)).
Axiom Equality_laws_dom_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (v: Ensemble X),
(f ∈ (s ⇸ t) ∧ v ⊆ t) ⇒(domain(f ⩥ v) = (domain(f) ∖ f∼[v])).
Axiom Equality_laws_dom_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(domain(p ⥷ q) = domain(p) ∪ domain(q)).
Axiom Equality_laws_dom_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ u)) ⇒(domain(p ⊗ q) = domain(p) ∩ domain(q)).
Axiom Equality_laws_dom_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒(domain(p ∥ q) = domain(p) × domain(q)).
Axiom Equality_laws_dom_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(domain(p ∪ q) = domain(p) ∪ domain(q)).
Axiom Equality_laws_dom_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t) ∧ domain(f) ◁ g = domain(g) ◁ f) ⇒(domain(f ∩ g) = domain(f) ∩ domain(g)).
Axiom Equality_laws_dom_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t) ∧ domain(f) ◁ g = domain(g) ◁ f) ⇒(domain(f ∖ g) = domain(f) ∖ domain(g)).
Axiom Equality_laws_dom_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒(domain((Singleton (x ↦ y))) = (Singleton (x))).
Axiom Equality_laws_dom_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ∧ r = ∅) ⇒(domain(r) = ∅).
Axiom Equality_laws_dom_18: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X),
(t /= ∅) ⇒(domain(s × t) = s).
