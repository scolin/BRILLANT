Require Export Bfunctions.

Open Scope eB_scope.

Axiom Monotonicity_laws_01: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ ((u ↔ v) ⊆ (s ↔ t))).
Axiom Monotonicity_laws_02: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ ((u ⇸ v) ⊆ (s ⇸ t))).
Axiom Monotonicity_laws_03: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ ((u ⤔ v) ⊆ (s ⤔ t))).
Axiom Monotonicity_laws_04: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ ((u → v) ⊆ (s → t))).
Axiom Monotonicity_laws_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ ((u ↣ v) ⊆ (s ↣ t))).
Axiom Monotonicity_laws_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ ((u ⤀ v) ⊆ (s ⤀ t))).
Axiom Monotonicity_laws_07: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (p: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ r ∈ (s ↔ t)) ⇒((r ⊆ p) ⇒ ((r∼) ⊆ (p∼))).
Axiom Monotonicity_laws_08: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (p: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ r ∈ (s ↔ t)) ⇒((r ⊆ p) ⇒ (domain(r) ⊆ domain(p))).
Axiom Monotonicity_laws_09: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (p: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ r ∈ (s ↔ t)) ⇒((r ⊆ p) ⇒ (range(r) ⊆ range(p))).
Axiom Monotonicity_laws_10: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (T*U)) (h: Ensemble (S*T)) (k: Ensemble (T*U)), (h ∈ (s ↔ t) ∧ k ∈ (t ↔ u) ∧ p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((p ⊆ h ∧ q ⊆ k) ⇒ ((p;q) ⊆ (h;k))).
Axiom Monotonicity_laws_11: forall (S: Type) (s: Ensemble S) (u: Ensemble S), ((u ⊆ s) ⇒ id(u) ⊆ id(s)).
Axiom Monotonicity_laws_12: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (p ∈ (s ↔ t) ∧ v ⊆ s ∧ r ∈ (s ↔ t) ∧ u ⊆ v) ⇒((u ⊆ v ∧ r ⊆ p) ⇒ ((u◁r) ⊆ (v◁p))).
Axiom Monotonicity_laws_13: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble T) (v: Ensemble T) (p: Ensemble (S*T)) (r: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ v ⊆ t ∧ r ∈ (s ↔ t) ∧ u ⊆ t) ⇒((r ⊆ p ∧ u ⊆ v) ⇒ ((r▷u) ⊆ (p▷v))).
Axiom Monotonicity_laws_14: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S) (r: Ensemble (S*T)) (p: Ensemble (S*T)), (p ∈ (s ↔ t) ∧ u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((v ⊆ u ∧ r ⊆ p) ⇒ ((u⩤r) ⊆ (v⩤p))).
Axiom Monotonicity_laws_15: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (r: Ensemble (S*T)) (u: Ensemble T) (v: Ensemble T), (p ∈ (s ↔ t) ∧ u ⊆ t ∧ r ∈ (s ↔ t) ∧ v ⊆ u) ⇒((r ⊆ p ∧ v ⊆ u) ⇒ ((r⩥u) ⊆ (p⩥v))).
Axiom Monotonicity_laws_16: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (p ∈ (s ↔ t) ∧ v ⊆ s ∧ p ∈ (s ↔ t) ∧ u ⊆ s) ⇒((r ⊆ p ∧ u ⊆ v) ⇒ ((r[u]) ⊆ (p[v]))).
Axiom Monotonicity_laws_17: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (h: Ensemble (S*T)) (q: Ensemble (S*T)) (p: Ensemble (S*T)), (h ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p ∈ (s ↔ t)) ⇒((p ⊆ h) ⇒ ((p⥷q) ⊆ (h⥷q))).
Axiom Monotonicity_laws_18: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (S*U)) (h: Ensemble (S*T)) (k: Ensemble (S*U)), (h ∈ (s ↔ t) ∧ k ∈ (s ↔ u) ∧ p ∈ (s ↔ t) ∧ q ∈ (s ↔ u)) ⇒((p ⊆ h ∧ q ⊆ k) ⇒ ((p⊗q) ⊆ (h⊗k))).
Axiom Monotonicity_laws_19: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ (prj1(u,v) ⊆ prj1(s,t))).
Axiom Monotonicity_laws_20: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble T), ((u ⊆ s ∧ v ⊆ t) ⇒ (prj2(u,v) ⊆ prj2(s,t))).
Axiom Monotonicity_laws_21: forall (S T U V: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V) (h: Ensemble (S*T)) (k: Ensemble (U*V)) (p: Ensemble (S*T)) (q: Ensemble (U*V)), (h ∈ (s ↔ t) ∧ k ∈ (u ↔ v) ∧ p ∈ (s ↔ t) ∧ q ∈ (u ↔ v)) ⇒((p ⊆ h ∧ q ⊆ k) ⇒ ((p∥q) ⊆ (h∥k))).

Close Scope eB_scope.
