Require Import eBnotations.

Axiom Equality_laws_inverse_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒((r∼)∼ = r).
Axiom Equality_laws_inverse_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((p;q)∼ = (q∼;p∼)).
Axiom Equality_laws_inverse_03: forall (U V W: Type)(s: Ensemble X),
() ⇒((id(s))∼ = (id(s))).
Axiom Equality_laws_inverse_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒((u ◁ r)∼ = r∼ ▷ u).
Axiom Equality_laws_inverse_05: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒((r ▷ v)∼ = v ◁ r∼).
Axiom Equality_laws_inverse_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(u: Ensemble X) (r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒((u ⩤ r)∼ = r∼ ⩥ u).
Axiom Equality_laws_inverse_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X) (v: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒((r ⩥ v)∼ = v ⩤ r∼).
Axiom Equality_laws_inverse_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((p ⥷ q)∼ = (p∼ ⩥ domain(q)) ∪ q∼).
Axiom Equality_laws_inverse_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒((p ∥ q)∼ = (p∼ ∥ q∼)).
Axiom Equality_laws_inverse_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((p ∪ q)∼ = p∼ ∪ q∼).
Axiom Equality_laws_inverse_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((p ∩ q)∼ = p∼ ∩ q∼).
Axiom Equality_laws_inverse_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((p ∖ q)∼ = p∼ ∖ q∼).
Axiom Equality_laws_inverse_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒(((Singleton (x↦y)))∼ = (Singleton (y↦x))).
Axiom Equality_laws_inverse_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ∧ r = ∅) ⇒(r∼ = ∅).
Axiom Equality_laws_inverse_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X),
() ⇒((s×t)∼ = t×s).
