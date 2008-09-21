Require Import eBnotations.

Axiom Monotonicity_laws_01: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (u ↔ v ⊆ s ↔ t)).
Axiom Monotonicity_laws_02: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (u ⇸ v ⊆ s ⇸ t)).
Axiom Monotonicity_laws_03: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (u ⤔ v ⊆ s ⤔ t)).
Axiom Monotonicity_laws_04: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (u → v ⊆ s → t)).
Axiom Monotonicity_laws_05: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (u ↣ v ⊆ s ↣ t)).
Axiom Monotonicity_laws_06: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (u ⤀ v ⊆ s ⤀ t)).
Axiom Monotonicity_laws_07: forall (U V W: Type)(s: Ensemble X),(t: Ensemble X)(r: Ensemble X) (p: Ensemble X),
(p ∈ (s ↔ t) ∧ r ∈ (s ↔ t)) ⇒((r ⊆ p) => (r∼ ⊆ p∼)).
Axiom Monotonicity_laws_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (p: Ensemble X),
(p ∈ (s ↔ t) ∧ r ∈ (s ↔ t)) ⇒((r ⊆ p) => (domain(r) ⊆ domain(p))).
Axiom Monotonicity_laws_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (p: Ensemble X),
(p ∈ (s ↔ t) ∧ r ∈ (s ↔ t)) ⇒((r ⊆ p) => (range(r) ⊆ range(p))).
Axiom Monotonicity_laws_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X) (h: Ensemble X) (k: Ensemble X),
(h ∈ (s ↔ t) ∧ k ∈ (t ↔ u) ∧ p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((p ⊆ h ∧ q ⊆ k) => ((p;q) ⊆ (h;k))).
Axiom Monotonicity_laws_11: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (u: Ensemble X),
(s ⊆ Typing_set ∧ u ⊆ Typing_set) ⇒((u ⊆ s) => id(u) ⊆ id(s))).
Axiom Monotonicity_laws_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(p ∈ (s ↔ t) ∧ v ⊆ s ∧ r ∈ (s ↔ t) ∧ u ⊆ v) ⇒((u ⊆ v ∧ r ⊆ p) => ((u◁r) ⊆ (v◁p))).
Axiom Monotonicity_laws_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X) (p: Ensemble X) (r: Ensemble X),
(p ∈ (s ↔ t) ∧ v ⊆ t ∧ r ∈ (s ↔ t) ∧ u ⊆ t) ⇒((r ⊆ p ∧ u ⊆ v) => ((r▷u) ⊆ (p▷v))).
Axiom Monotonicity_laws_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X) (r: Ensemble X) (p: Ensemble X),
(p ∈ (s ↔ t) ∧ u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((v ⊆ u ∧ r ⊆ p) => ((u⩤r) ⊆ (v⩤p))).
Axiom Monotonicity_laws_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(p ∈ (s ↔ t) ∧ u ⊆ t ∧ r ∈ (s ↔ t) ∧ v ⊆ u) ⇒((r ⊆ p ∧ v ⊆ u) => ((r⩥u) ⊆ (p⩥v))).
Axiom Monotonicity_laws_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (r: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(p ∈ (s ↔ t) ∧ v ⊆ s ∧ p ∈ (s ↔ t) ∧ u ⊆ s) ⇒((r ⊆ p ∧ u ⊆ v) => (r[u] ⊆ p[v])).
Axiom Monotonicity_laws_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(h: Ensemble X) (q: Ensemble X) (p: Ensemble X),
(h ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p ∈ (s ↔ t)) ⇒((p ⊆ h) => ((p⥷q) ⊆ (h⥷q))).
Axiom Monotonicity_laws_18: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X) (h: Ensemble X) (k: Ensemble X),
(h ∈ (s ↔ t) ∧ k ∈ (s ↔ u) ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ u)) ⇒((p ⊆ h ∧ q ⊆ k) => ((p⊗q) ⊆ (h⊗k))).
Axiom Monotonicity_laws_19: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (prj1(u,v) ⊆ prj1(s,t))).
Axiom Monotonicity_laws_20: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set ∧ u ⊆ Typing_set ∧ v ⊆ Typing_set) ⇒((u ⊆ s ∧ v ⊆ t) => (prj2(u,v) ⊆ prj2(s,t))).
Axiom Monotonicity_laws_21: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(h: Ensemble X) (k: Ensemble X) (p: Ensemble X) (q: Ensemble X),
(h ∈ (s ↔ t) ∧ k ∈ (u ↔ v) ∧ p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒((p ⊆ h ∧ q ⊆ k) => ((p∥q) ⊆ (h∥k))).
