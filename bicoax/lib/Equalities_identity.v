Require Export Bfunctions.

Open Scope eB_scope.

Axiom Equality_laws_id_01: forall (S: Type) (u: Ensemble S) (v: Ensemble S), (id(u ∪ v) = id(u) ∪ id(v)).
Axiom Equality_laws_id_02: forall (S: Type) (u: Ensemble S) (v: Ensemble S), (id(u ∩ v) = id(u) ∩ id(v)).
Axiom Equality_laws_id_03: forall (S: Type) (u: Ensemble S) (v: Ensemble S), (id(u ∖ v) = id(u) ∖ id(v)).
Axiom Equality_laws_id_04: forall (S: Type) (x: S) (s: Ensemble S), (x ∈ s) ⇒(id((Singleton (x))) = (Singleton (x↦x)) ).
Axiom Equality_laws_id_05: forall (S: Type) (u: Ensemble S),(u = ∅) ⇒(id(u) = ∅).

Close Scope eB_scope.
