Require Export Bfunctions.

Open Scope eB_scope.

Theorem Equality_laws_domsub_01: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ domain(r) ∩  u = ∅) ⇒(u ⩤ r = r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_02: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (r: Ensemble (S*T)), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s)) ⇒(u ⩤ r = r ⩥ (r[u])).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_03: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (T*S)) (r: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ p ∈ (t ↔ u)) ⇒(u ⩤ (r;p) = ((u ⩤ r);p)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_04: forall (S: Type) (s: Ensemble S) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s) ⇒(u ⩤ id(v) = id(v ∖ u)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S) (r: Ensemble (S*T)), (u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t)) ⇒(u ⩤ ( v ◁ r) = (v ∖ u) ◁ r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (w: Ensemble T) (r: Ensemble (S*T)), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ w ⊆ t) ⇒(u ⩤ (r ▷ w) = (u ⩤ r) ▷ w).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_07: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S) (r: Ensemble (S*T)), (u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t)) ⇒(u ⩤ ( v ⩤ r) = (u ∪ v) ⩤ r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_08: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (w: Ensemble T) (r: Ensemble (S*T)), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ w ⊆ t) ⇒(u ⩤ (r ⩥ w) = (u ⩤ r) ⩥ w).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_09: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ⩤ (p ⥷ q) = (u ⩤ p) ⥷ (u ⩤ q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_10: forall (S T V: Type) (s: Ensemble S) (t: Ensemble T) (v: Ensemble V) (p: Ensemble (S*T)) (q: Ensemble (S*V)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ v)) ⇒((u ⩤ p) ⊗ (u ⩤ q) = u ⩤ (p ⊗ q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_11: forall (S T Z: Type) (s: Ensemble S) (t: Ensemble T) (z: Ensemble Z) (p: Ensemble (S*T)) (q: Ensemble (S*Z)) (u: Ensemble T) (v: Ensemble Z), (u ⊆ t ∧ v ⊆ z ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ z)) ⇒(((p ⩥ u) ⊗ (q ⩥ v)) ⊆ ((p ⊗ q) ⩥ (u×v))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_12: forall (S T W Z: Type) (s: Ensemble S) (t: Ensemble T) (w: Ensemble W) (z: Ensemble Z) (p: Ensemble (S*W)) (q: Ensemble (T*Z)) (u: Ensemble S) (v: Ensemble T), (u ⊆ s ∧ v ⊆ t ∧ p ∈ (s ↔ w) ∧ q ∈ (t ↔ z)) ⇒(((u ⩤ p) ∥ (v ⩤ q)) ⊆ ((u×v) ⩤ (p ∥ q))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_13: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ⩤ (p ∪ q) = (u ⩤ p) ∪ (u ⩤ q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_14: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ⩤ (p ∩ q) = (u ⩤ p) ∩ (u ⩤ q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_15: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ t)) ⇒(u ⩤ (p ∖ q) = (u ⩤ p) ∖ q).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_16: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (x: S) (y: T), (u ⊆ s ∧ x ∈ s ∧ y ∈ t ∧ x ∉ u) ⇒(u ⩤ (Singleton (x↦y)) = (Singleton (x↦y))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_17: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (x: S) (y: T), (u ⊆ s ∧ x ∈ s ∧ y ∈ t ∧ x ∈ u) ⇒(u ⩤ (Singleton (x↦y)) = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_18: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (r: Ensemble (S*T)), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ domain(r) ⊆ u) ⇒(u ⩤ r = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_19: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s) ⇒(u ⩤ (v×t) = (v ∖ u) × t).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_20: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((u ∪ v) ⩤ r = (u ⩤ r) ∩ (v ⩤ r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_21: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((u ∩ v) ⩤ r = (u ⩤ r) ∪ (v ⩤ r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_22: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((u ∖ v) ⩤ r = (u ⩤ r) ∪ (v ⩤ r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_23: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(domain(r) ⩤ r = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_24: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (v: Ensemble T), (f ∈ (s ⇸ t) ∧ v ⊆ t) ⇒(f∼[v] ⩤ f = f ⩥ v).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_domsub_25: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(∅ ⩤ r = r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
