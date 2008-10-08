Require Export Bfunctions.

Open Scope eB_scope.

Theorem Equality_laws_dom_01: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)), (f ∈ (s → t)) ⇒(domain(f) = s).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_02: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t)) ⇒(domain(r∼) = range(r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_03: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒(domain(p;q) = p∼[domain(q)]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_04: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (t ↔ u) ∧ range(p) ⊆ domain(q)) ⇒(domain(p;q) = domain(p)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_05: forall (S: Type) (s: Ensemble S), (domain(id(s)) = s).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (r: Ensemble (S*T)), (u ⊆ s ∧ r ∈ (s ↔ t)) ⇒(domain(u ◁ r) = (u ∩ domain(r))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_07: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t) ⇒(domain(r ▷ v) = r∼[v]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_08: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (r: Ensemble (S*T)), (u ⊆ s ∧ r ∈ (s ↔ t)) ⇒(domain(u ⩤ r) = (domain(r) ∖ u)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_09: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (v: Ensemble T), (f ∈ (s ⇸ t) ∧ v ⊆ t) ⇒(domain(f ⩥ v) = (domain(f) ∖ (f∼[v]))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_10: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(domain(p ⥷ q) = domain(p) ∪ domain(q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_11: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (S*U)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ u)) ⇒(domain(p ⊗ q) = domain(p) ∩ domain(q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_12: forall (S T U V: Type)(s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V)(p: Ensemble (S*T)) (q: Ensemble (U*V)), (p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒(domain(p ∥ q) = domain(p) × domain(q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_13: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(domain(p ∪ q) = domain(p) ∪ domain(q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_14: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (g: Ensemble (S*T)), (f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t) ∧ domain(f) ◁ g = domain(g) ◁ f) ⇒(domain(f ∩ g) = domain(f) ∩ domain(g)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_15: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (g: Ensemble (S*T)), (f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t) ∧ domain(f) ◁ g = domain(g) ◁ f) ⇒(domain(f ∖ g) = domain(f) ∖ domain(g)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_16: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T), (x ∈ s ∧ y ∈ t) ⇒(domain((Singleton (x ↦ y))) = (Singleton (x))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_17: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ∧ r = ∅) ⇒(domain(r) = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_dom_18: forall (S T: Type) (s: Ensemble S) (t: Ensemble T), (t <> ∅) ⇒(domain(s × t) = s).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
