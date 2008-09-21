Require Import eBnotations.

Axiom Inclusion_laws_01: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ⤖ t ⊆ s ↠ t).
Axiom Inclusion_laws_02: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ⤖ t ⊆ s ↣ t).
Axiom Inclusion_laws_03: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ↠ t ⊆ s ⤀ t).
Axiom Inclusion_laws_04: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ↣ t ⊆ s ⤔ t).
Axiom Inclusion_laws_05: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ↠ t ⊆ s → t).
Axiom Inclusion_laws_06: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ↣ t ⊆ s → t).
Axiom Inclusion_laws_07: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ⤀ t ⊆ s ⇸ t).
Axiom Inclusion_laws_08: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ⤔ t ⊆ s ⇸ t).
Axiom Inclusion_laws_09: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s → t ⊆ s ⇸ t).
Axiom Inclusion_laws_10: forall (U V W: Type)(Typing_set: Ensemble X)(s: Ensemble X) (t: Ensemble X),
(s ⊆ Typing_set ∧ t ⊆ Typing_set) ⇒(s ⇸ t ⊆ s ↔ t).
Axiom Inclusion_laws_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(id(domain(r)) ⊆ (r;r∼)).
Axiom Inclusion_laws_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(id(range(r)) ⊆ (r∼;r)).
Axiom Inclusion_laws_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒((u◁r) ⊆ r).
Axiom Inclusion_laws_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒((r▷v) ⊆ r).
Axiom Inclusion_laws_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒((u⩤r) ⊆ r).
Axiom Inclusion_laws_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒((r⩥v) ⊆ r).
Axiom Inclusion_laws_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(r: Ensemble X) (p: Ensemble X) (q: Ensemble X),
(r∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ q ∈ (t ↔ u)) ⇒((r;(p∩q)) ⊆ ((r;p)∩(r;q))).
Axiom Inclusion_laws_18: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(r: Ensemble X) (p: Ensemble X) (q: Ensemble X),
(r∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ q ∈ (t ↔ u)) ⇒(((r;p) ∖ (r;q)) ⊆ (r;(p ∖ q))).
Axiom Inclusion_laws_19: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X) (r: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u)) ⇒(((p∩q);r) ⊆ ((p;r)∩(q;r))).
Axiom Inclusion_laws_20: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X) (r: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u)) ⇒(((p;r) ∖ (q;r)) ⊆ ((p ∖ q);r)).
Axiom Inclusion_laws_21: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X) (r: Ensemble X),
(r ∈ (s ↔ t) ∧ u ⊆ s ∧ v ⊆ s) ⇒((r[u ∩ v]) ⊆ (r[u] ∩ r[v])).
Axiom Inclusion_laws_22: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (v: Ensemble X) (r: Ensemble X),
(r ∈ (s ↔ t) ∧ u ⊆ s ∧ v ⊆ s) ⇒((r[u] ∖ r[v]) ⊆ (r[u ∖ v])).
Axiom Inclusion_laws_23: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((domain(p ∩ q)) ⊆ (domain(p) ∩ domain(q))).
Axiom Inclusion_laws_24: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((domain(p) ∖ domain(q)) ⊆ (domain(p ∖ q))).
Axiom Inclusion_laws_25: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((range(p ∩ q)) ⊆ (range(p) ∩ range(q))).
Axiom Inclusion_laws_26: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((range(p) ∖ range(q)) ⊆ (range(p ∖ q))).
Axiom Inclusion_laws_27: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s) ⇒(((p ∩ q)[u]) ⊆ (p[u] ∩ q[u])).
Axiom Inclusion_laws_28: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s) ⇒((p[u] ∖ q[u]) ⊆ ((p ∖ q)[u])).
