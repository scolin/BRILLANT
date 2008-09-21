Require Import eBnotations.

Axiom Equality_laws_image_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ v) ∧ u ⊆ s ) ⇒((p;q)[u] = q[p[u]]).
Axiom Equality_laws_image_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X),
(r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ domain(r)) ⇒((r;r∼)[u] = u ).
Axiom Equality_laws_image_03: forall (U V W: Type)(s: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s) ⇒(id(u)[v] = u ∩ v).
Axiom Equality_laws_image_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((u ◁ r)[v] = r[u ∩ v]).
Axiom Equality_laws_image_05: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t ∧ u ⊆ s) ⇒((r ▷ v)[u] = r[u] ∩ v).
Axiom Equality_laws_image_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((u ⩤ r)[v] = r[u ∖ v]).
Axiom Equality_laws_image_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t ∧ u ⊆ s) ⇒((r ⩥ v)[u] = r[u] ∖ v).
Axiom Equality_laws_image_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s ) ⇒((p ⥷ q)[u] = (domain(q)⩤p)[u] ∪ q[u]).
Axiom Equality_laws_image_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ v) ∧ u ⊆ s ) ⇒((p ⊗ q)[u] = (p∼;(u◁q))).
Axiom Equality_laws_image_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (w: Ensemble X) (z: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ w ↔ z ∧ u ⊆ s ∧ v ⊆ w) ⇒((p ∥ q)[u×v] = p[u] × q[v]).
Axiom Equality_laws_image_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((id(s) ∥ q)[p] = (p;q)).
Axiom Equality_laws_image_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s) ⇒((p ∪ q)[u] = p[u] ∪ q[u]).
Axiom Equality_laws_image_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ (p ▷ range(q)) = (q ▷ range(p))) ⇒((p ∩ q)[u] = p[u] ∩ q[u]).
Axiom Equality_laws_image_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X) (u: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ (p ▷ range(q)) = (q ▷ range(p))) ⇒((p ∖ q)[u] = p[u] ∖ q[u]).
Axiom Equality_laws_image_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X) (u: Ensemble X),
(x ∈ s ∧ y ∈ (t ∧ u) ⊆ s ∧ x ∈ u) ⇒((Singleton (x↦y))[u]= (Singleton (y))).
Axiom Equality_laws_image_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X) (u: Ensemble X),
(x ∈ s ∧ y ∈ (t ∧ u) ⊆ s ∧ x /∈ u) ⇒((Singleton (x↦y))[u]= ∅).
Axiom Equality_laws_image_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X),
(r ∈ (s ↔ t) ∧ u ⊆ s ∧ (domain(r) ∩ u) = ∅) ⇒(r[u] = ∅).
Axiom Equality_laws_image_18: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ u ∩ v /= ∅) ⇒((u×t)[v] = t).
Axiom Equality_laws_image_19: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s ∧ u ∩ v = ∅) ⇒((u×t)[v] = ∅).
Axiom Equality_laws_image_20: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∪ v] = r[u] ∪ r[v]).
Axiom Equality_laws_image_21: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∩ v] = r[u] ∩ r[v]).
Axiom Equality_laws_image_22: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∖ v] = r[u] ∖ r[v]).
Axiom Equality_laws_image_23: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ x ∈ domain(f)) ⇒(f[(Singleton (x))] = (Singleton (f(x)))).
Axiom Equality_laws_image_24: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(r[∅] = ∅).
Axiom Equality_laws_image_25: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(r[domain(r)] = range(r)).
Axiom Equality_laws_image_26: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ) ⇒(r∼[range(r)] = domain(r)).
