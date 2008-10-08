Require Export Bfunctions.

Open Scope eB_scope.

Theorem Equality_laws_image_01: forall (S T V: Type) (s: Ensemble S) (t: Ensemble T) (v: Ensemble V) (p: Ensemble (S*T)) (q: Ensemble (T*V)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (t ↔ v) ∧ u ⊆ s ) ⇒((p;q)[u] = q[p[u]]).
Proof.
intros S T V s t v p q u H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

inversion H0.
induction H1.
inversion H3.
inversion H5.
compute; apply image_intro with x1.
split; [ | intuition ].
compute; apply image_intro with x0.
intuition.

inversion H0.
induction H1.
inversion H1.
induction H4.
compute; apply image_intro with x1.
split; [ assumption | ].
constructor; exists x0; intuition.
Qed.

Theorem Equality_laws_image_02: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S), (r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ domain(r)) ⇒((r;r∼)[u] = u ).
Proof.
intros S T s t r u H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

inversion H0.
induction H1.
inversion H3.
inversion H5.
assert (x=x0).
decompose [and] H.
inversion H11.
apply H12 with x1; [ | constructor] ; intuition.
rewrite H8; assumption.

compute; apply image_intro with x.
split; [ assumption | ].
decompose [and] H.
generalize (H2 x H0); intros H5.
inversion H5.
inversion H1.
constructor; exists x0; split; [ | constructor ]; assumption.
Qed.

Theorem Equality_laws_image_03: forall (S: Type) (s: Ensemble S) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s) ⇒(id(u)[v] = u ∩ v).
Proof.
intros S s u v H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
induction H0.
inversion H1.
inversion H4.
split; [ assumption | rewrite <- H5; assumption ].

induction H0.
compute; apply image_intro with x.
split; [ assumption | constructor; [ constructor; assumption | reflexivity ] ].
Qed.

Theorem Equality_laws_image_04: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((u ◁ r)[v] = r[u ∩ v]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t ∧ u ⊆ s) ⇒((r ▷ v)[u] = r[u] ∩ v).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((u ⩤ r)[v] = r[u ∖ v]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_07: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t ∧ u ⊆ s) ⇒((r ⩥ v)[u] = r[u] ∖ v).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_08: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s ) ⇒((p ⥷ q)[u] = (domain(q)⩤p)[u] ∪ q[u]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_09: forall (S T V: Type) (s: Ensemble S) (t: Ensemble T) (v: Ensemble V) (p: Ensemble (S*T)) (q: Ensemble (S*V)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ v) ∧ u ⊆ s ) ⇒((p ⊗ q)[u] = (p∼;(u◁q))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_10: forall (S T W Z: Type) (s: Ensemble S) (t: Ensemble T) (w: Ensemble W) (z: Ensemble Z) (p: Ensemble (S*T)) (q: Ensemble (W*Z)) (u: Ensemble S) (v: Ensemble W), (p ∈ (s ↔ t) ∧ q ∈ (w ↔ z) ∧ u ⊆ s ∧ v ⊆ w) ⇒((p ∥ q)[u×v] = p[u] × q[v]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_11: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((id(s) ∥ q)[p] = (p;q)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_12: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s) ⇒((p ∪ q)[u] = p[u] ∪ q[u]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_13: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ (p ▷ range(q)) = (q ▷ range(p))) ⇒((p ∩ q)[u] = (p[u]) ∩ (q[u])).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_14: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ (p ▷ range(q)) = (q ▷ range(p))) ⇒((p ∖ q)[u] = (p[u]) ∖ (q[u])).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_15: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (u: Ensemble S), (x ∈ s ∧ y ∈ t ∧ u ⊆ s ∧ x ∈ u) ⇒((Singleton (x↦y))[u]= (Singleton (y))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_16: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (u: Ensemble S), (x ∈ s ∧ y ∈ t ∧ u ⊆ s ∧ x ∉ u) ⇒((Singleton (x↦y))[u]= ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_17: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S), (r ∈ (s ↔ t) ∧ u ⊆ s ∧ (domain(r) ∩ u) = ∅) ⇒(r[u] = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_18: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ u ∩ v <> ∅) ⇒((u×t)[v] = t).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_19: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ u ∩ v = ∅) ⇒((u×t)[v] = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_20: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (r ∈ (s ↔ t) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∪ v] = r[u] ∪ r[v]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_21: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∩ v] = (r[u]) ∩ (r[v])).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_22: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S),(r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∖ v] = (r[u]) ∖ (r[v])).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_23: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (x: S), (f ∈ (s ⇸ t) ∧ x ∈ domain(f)) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), f[(Singleton (x))] = (Singleton (app f x applicable_f))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_24: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r[∅] = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_25: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r[domain(r)] = range(r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_image_26: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r∼[range(r)] = domain(r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
