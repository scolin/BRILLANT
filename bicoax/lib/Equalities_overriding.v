Require Export Bfunctions.

Open Scope eB_scope.

Theorem Equality_laws_override_01: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (r: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (s ↔ t) ) ⇒(p ⥷ (q ⥷ r) = (p ⥷ q) ⥷ r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_override_02: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ domain(q) ◁ p = domain(p) ◁ q) ⇒(p ⥷ q = p ∪ q).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_override_03: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(∅ ⥷ r = r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_override_04: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r ⥷ ∅ = r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_override_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (v: Ensemble T), (x ∈ s ∧ v ⊆ t ∧ y ∈ t) ⇒(((Singleton (x))×v) ⥷ (Singleton (x↦y)) = (Singleton (x↦y))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_override_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (u: Ensemble S), (u ⊆ s ∧ y ∈ t ∧ x ∈ s) ⇒((u × (Singleton (y))) ⥷ (Singleton (x↦y)) = (u ∪ (Singleton (x))) × (Singleton (y))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
