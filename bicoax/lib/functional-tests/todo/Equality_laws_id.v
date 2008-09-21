Require Import eBnotations.

Axiom Equality_laws_id_01: forall (U V W: Type)(s: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s) ⇒(id(u ∪ v) = id(u) ∪ id(v)).
Axiom Equality_laws_id_02: forall (U V W: Type)(s: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s) ⇒(id(u ∩ v) = id(u) ∩ id(v)).
Axiom Equality_laws_id_03: forall (U V W: Type)(s: Ensemble X)(u: Ensemble X) (v: Ensemble X),
(u ⊆ s ∧ v ⊆ s) ⇒(id(u ∖ v) = id(u) ∖ id(v)).
Axiom Equality_laws_id_04: forall (U V W: Type)(s: Ensemble X)(x: Ensemble X),
(x ∈ s) ⇒(id((Singleton (x))) = (Singleton (x↦x)) ).
Axiom Equality_laws_id_05: forall (U V W: Type)(s: Ensemble X)(u: Ensemble X),
(u ⊆ s ∧ u = ∅) ⇒(id(u) = ∅).
