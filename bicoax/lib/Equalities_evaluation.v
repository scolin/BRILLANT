Require Export Bfunctions.

Open Scope eB_scope.

Theorem Equality_laws_funct_01: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (x: S), (f ∈ (s ⤔ t) ∧ x ∈ domain(f)) ⇒( exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_invf:(In (partial_function t s) (inverse f) /\ In (domain (inverse f)) (app f x applicable_f)), app (f∼) (app f x applicable_f) applicable_invf = x).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_02: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (T*U)) (x: S), (p ∈ (s ⇸ t) ∧ q ∈ (t ⇸ u) ∧ x ∈ domain(p;q)) ⇒( exists applicable_pq:(In (partial_function s u) (composition p q) /\ In (domain (composition p q)) x), exists applicable_p:(In (partial_function s t) p /\ In (domain p) x), exists applicable_q:(In (partial_function t u) q /\ In (domain q) (app p x applicable_p)), app (p;q) x applicable_pq = app q (app p x applicable_p) applicable_q).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_03: forall (S: Type) (s: Ensemble S) (x: S), (x ∈ s) ⇒(exists applicable_id:(In (partial_function s s) (id s) /\ In (domain (id s)) x), app (id(s)) x applicable_id = x).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_04: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (u: Ensemble S) (x: S), (u ⊆ s ∧ f ∈ (s ⇸ t) ∧ x ∈ (u ∩ domain(f))) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_domresf:(In (partial_function s t) (u ◁ f) /\ In (domain (u ◁ f)) x), app (u ◁ f) x applicable_domresf = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (v: Ensemble T) (x: S), (f ∈ (s ⇸ t) ∧ v ⊆ t ∧ x ∈ (f∼[v])) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_ranresf:(In (partial_function s t) (f ▷ v) /\ In (domain (f ▷ v)) x), app (f ▷ v) x applicable_ranresf = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (u: Ensemble S) (x: S), (u ⊆ s ∧ f ∈ (s ⇸ t) ∧ x ∈ (domain(f)∖u)) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_domsubf:(In (partial_function s t) (u ⩤ f) /\ In (domain (u ⩤ f)) x), app (u ⩤ f) x applicable_domsubf = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_07: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (v: Ensemble T) (x: S), (f ∈ (s ⇸ t) ∧ v ⊆ t ∧ x ∈ (domain(f) ∖ (f∼[v]))) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_ransubf:(In (partial_function s t) (f ⩥ v) /\ In (domain (f ⩥ v)) x), app (f ⩥ v) x applicable_ransubf = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_08: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (g: Ensemble (S*T)) (x: S), (f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)  ∧ x ∈ (domain(f)∖domain(g))) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_overf:(In (partial_function s t) (f ⥷ g) /\ In (domain (f ⥷ g)) x), app (f ⥷ g) x applicable_overf = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_09: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (g: Ensemble (S*T)) (x: S), (f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)  ∧ x ∈ domain(g)) ⇒(exists applicable_g:(In (partial_function s t) g /\ In (domain g) x), exists applicable_overf:(In (partial_function s t) (f ⥷ g) /\ In (domain (f ⥷ g)) x), app (f ⥷ g) x applicable_overf = app g x applicable_g).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_10: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (f: Ensemble (S*T)) (g: Ensemble (S*U)) (x: S), (f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ u)  ∧ x ∈ (domain(f) ∩ domain(g))) ⇒(exists applicable_fg:(In (partial_function s (times t u)) (direct_product f g) /\ In (domain (direct_product f g)) x), exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_g:(In (partial_function s u) g /\ In (domain g) x), app (f ⊗ g) x applicable_fg = ((app f x applicable_f) ↦ (app g x applicable_g))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_11: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T), (x ∈ s ∧ y ∈ t) ⇒(exists applicable_prj1:(In (partial_function (times s t) s) (prj1(s,t)) /\ In (domain (prj1(s,t))) (x,y)), app (prj1(s,t)) (x,y) applicable_prj1 = x).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_12: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T), (x ∈ s ∧ y ∈ t) ⇒(exists applicable_prj2:(In (partial_function (times s t) t) (prj2(s,t)) /\ In (domain (prj2(s,t))) (x,y)), app (prj2(s,t)) (x,y) applicable_prj2 = y).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_13: forall (S T U V: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V) (f: Ensemble (S*T)) (g: Ensemble (U*V)) (x: S) (y:U), (f ∈ (s ⇸ t) ∧ g ∈ (u ⇸ v)  ∧ x ∈ domain(f) ∧ y ∈ domain(g)) ⇒(exists applicable_fg:(In (partial_function (times s u) (times t v)) (parallel_product f g) /\ In (domain (parallel_product f g)) (x,y)), exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_g:(In (partial_function u v) g /\ In (domain g) y), app (f ∥ g) (x,y) applicable_fg = ((app f x applicable_f) ↦ (app g y applicable_g))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_14: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (g: Ensemble (S*T)) (x: S), (f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)  ∧ domain(g)◁f = domain(f)◁g ∧ x ∈ domain(f)) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_fug:(In (partial_function s t) (f ∪ g) /\ In (domain (f ∪ g)) x), app (f ∪ g) x applicable_fug = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_15: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (g: Ensemble (S*T)) (x: S), (f ∈ (s ⇸ t) ∧ g ∈ (s ↔ t)  ∧ x ∈ domain(f∖g)) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), exists applicable_fming:(In (partial_function s t) (f ∖ g) /\ In (domain (f ∖ g)) x), app (f ∖ g) x applicable_fming = app f x applicable_f).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_16: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T), (x ∈ s ∧ y ∈ t) ⇒(exists applicable_sing:(In (partial_function s t) (Singleton (x↦y)) /\ In (domain (Singleton (x↦y))) x), app (Singleton (x↦y)) x applicable_sing = y).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_funct_17: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (u: Ensemble S), (u ⊆ s ∧ x ∈ u ∧ y ∈ t) ⇒(exists applicable_using:(In (partial_function s t) (u×(Singleton (y))) /\ In (domain (u×(Singleton (y)))) x), app (u×(Singleton (y))) x applicable_using = y).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
