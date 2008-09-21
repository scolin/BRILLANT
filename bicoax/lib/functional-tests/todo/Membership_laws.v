Require Import eBnotations.

Axiom Membership_laws_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(r∼ ∈ (t ↔ s)).
Axiom Membership_laws_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X),
(f ∈ (s ⤔ t)) ⇒(f∼ ∈ (t ⇸ s)).
Axiom Membership_laws_03: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X),
(f ∈ (s ⤔ t)) ⇒(f∼ ∈ (t ⤔ s)).
Axiom Membership_laws_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X),
(f ∈ (s ⤖ t)) ⇒(f∼ ∈ (t ⤖ s)).
Axiom Membership_laws_05: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(domain(r) ⊆ s).
Axiom Membership_laws_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t)) ⇒(range(r) ⊆ t).
Axiom Membership_laws_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((p;q) ∈ (s ↔ u)).
Axiom Membership_laws_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (t ⇸ u)) ⇒((f;g) ∈ (s ⇸ u)).
Axiom Membership_laws_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (t ⤔ u)) ⇒((f;g) ∈ (s ⤔ u)).
Axiom Membership_laws_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤀ t) ∧ g ∈ (t ⤀ u)) ⇒((f;g) ∈ (s ⤀ u)).
Axiom Membership_laws_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ↠ t) ∧ g ∈ (t → u)) ⇒((f;g) ∈ (s → u)).
Axiom Membership_laws_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤖ t) ∧ g ∈ (t ↣ u)) ⇒((f;g) ∈ (s ↣ u)).
Axiom Membership_laws_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ↠ t) ∧ g ∈ (t ↠ u)) ⇒((f;g) ∈ (s ↠ u)).
Axiom Membership_laws_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤖ t) ∧ g ∈ (t ⤖ u)) ⇒((f;g) ∈ (s ⤖ u)).
Axiom Membership_laws_15: forall (U V W: Type)(s: Ensemble X),
() ⇒(id(s) ∈ (s ⤖ s)).
Axiom Membership_laws_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒((u ◁ r) ∈ (u ↔ t)).
Axiom Membership_laws_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (v: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒((r ▷ v) ∈ (s ↔ v)).
Axiom Membership_laws_18: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(r: Ensemble X),
(u ⊆ s ∧ r ∈ (s ↔ t)) ⇒((u ⩤ r) ∈ (s ∖ u) ↔ t).
Axiom Membership_laws_19: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (v: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ∧ v ⊆ t) ⇒((r ⩥ v) ∈ s ↔ (t ∖ v)).
Axiom Membership_laws_20: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(r: Ensemble X),
(r ∈ (s ↔ t) ∧ u ⊆ s) ⇒(r[u] ⊆ t).
Axiom Membership_laws_21: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒((p⥷q) ∈ (s ↔ t)).
Axiom Membership_laws_22: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)) ⇒((f⥷g) ∈ (s ⇸ t)).
Axiom Membership_laws_23: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (s ⤔ t) ∧  range(g) ∩ range(domain(g)⩤f) = ∅) ⇒((f⥷g) ∈ (s ⤔ t)).
Axiom Membership_laws_24: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⤀ t)) ⇒((f⥷g) ∈ (s ⤀ t)).
Axiom Membership_laws_25: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s → t) ) ⇒((f⥷g) ∈ (s → t)).
Axiom Membership_laws_26: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s → t) ∧ g ∈ (s ⇸ t)) ⇒((f⥷g) ∈ (s → t)).
Axiom Membership_laws_27: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ↠ t)) ⇒((f⥷g) ∈ (s ↠ t)).
Axiom Membership_laws_28: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (s ↔ u)) ⇒((p⊗q) ∈ s ↔ (t×u)).
Axiom Membership_laws_29: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ u)) ⇒((f⊗g) ∈ s ⇸ (t×u)).
Axiom Membership_laws_30: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (s ⤔ u)) ⇒((f⊗g) ∈ s ⤔ (t×u)).
Axiom Membership_laws_31: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s → t) ∧ g ∈ (s → u)) ⇒((f⊗g) ∈ s → (t×u)).
Axiom Membership_laws_32: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ↣ t) ∧ g ∈ (s ↣ u)) ⇒((f⊗g) ∈ s ↣ (t×u)).
Axiom Membership_laws_33: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ↠ t) ∧ g ∈ (s ↠ u)) ⇒((f⊗g) ∈ s ↠ (t×u)).
Axiom Membership_laws_34: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤖ t) ∧ g ∈ (s ⤖ u)) ⇒((f⊗g) ∈ s ⤖ (t×u)).
Axiom Membership_laws_35: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X),
() ⇒(prj1(s,t) ∈ (s×t) → s).
Axiom Membership_laws_36: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X),
() ⇒(prj2(s,t) ∈ (s×t) → t).
Axiom Membership_laws_37: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(p: Ensemble X) (q: Ensemble X),
(p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒((f∥q) ∈ (s×u) ↔ (t×v)).
Axiom Membership_laws_38: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (u ⇸ v)) ⇒((f∥g) ∈ (s×u) ⇸ (t×v)).
Axiom Membership_laws_39: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (u ⤔ v)) ⇒((f∥g) ∈ (s×u) ⤔ (t×v)).
Axiom Membership_laws_40: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤀ t) ∧ g ∈ (u ⤀ v)) ⇒((f∥g) ∈ (s×u) ⤀ (t×v)).
Axiom Membership_laws_41: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s → t) ∧ g ∈ (u → v)) ⇒((f∥g) ∈ (s×u) → (t×v)).
Axiom Membership_laws_42: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ↣ t) ∧ g ∈ (u ↣ v)) ⇒((f∥g) ∈ (s×u) ↣ (t×v)).
Axiom Membership_laws_43: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ↠ t) ∧ g ∈ (u ↠ v)) ⇒((f∥g) ∈ (s×u) ↠ (t×v)).
Axiom Membership_laws_44: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X) (v: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤖ t) ∧ g ∈ (u ⤖ v)) ⇒((f∥g) ∈ (s×u) ⤖ (t×v)).
Axiom Membership_laws_45: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t) ∧ (domain(g)◁ f) = (domain(f)◁ g)) ⇒((f ∪ g) ∈ (s ⇸ t)).
Axiom Membership_laws_46: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (s ⤔ t) ∧ (domain(g)◁ f) = (domain(f)◁ g) ∧ (f ▷ range(g)) = (g ▷ range(f))) ⇒((f ∪ g) ∈ (s ⤔ t)).
Axiom Membership_laws_47: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ↔ t)) ⇒((f ∩ g) ∈ (s ⇸ t)).
Axiom Membership_laws_48: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (s ↔ t)) ⇒((f ∩ g) ∈ (s ⤔ t)).
Axiom Membership_laws_49: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X),
(f ∈ (s ⤔ t) ∧ g ∈ (s ↔ t)) ⇒((f ∖ g) ∈ (s ⤔ t)).
Axiom Membership_laws_50: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒((Singleton (x↦y)) ∈ (s ⇸ t)).
Axiom Membership_laws_51: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X),
() ⇒((s×t) ∈ (s ↔ t)).
Axiom Membership_laws_52: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ x ∈ domain(f)) ⇒(f(x) ∈ t).
