Require Export Bfunctions.

Open Scope eB_scope.

Axiom Equality_laws_image_01: forall (S T V: Type) (s: Ensemble S) (t: Ensemble T) (v: Ensemble V) (p: Ensemble (S*T)) (q: Ensemble (T*V)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (t ↔ v) ∧ u ⊆ s ) ⇒((p;q)[u] = q[p[u]]).
Axiom Equality_laws_image_02: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S), (r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ domain(r)) ⇒((r;r∼)[u] = u ).
Axiom Equality_laws_image_03: forall (S: Type) (s: Ensemble S) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s) ⇒(id(u)[v] = u ∩ v).
Axiom Equality_laws_image_04: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((u ◁ r)[v] = r[u ∩ v]).
Axiom Equality_laws_image_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t ∧ u ⊆ s) ⇒((r ▷ v)[u] = r[u] ∩ v).
Axiom Equality_laws_image_06: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ∧ v ⊆ s) ⇒((u ⩤ r)[v] = r[u ∖ v]).
Axiom Equality_laws_image_07: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t ∧ u ⊆ s) ⇒((r ⩥ v)[u] = r[u] ∖ v).
Axiom Equality_laws_image_08: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s ) ⇒((p ⥷ q)[u] = (domain(q)⩤p)[u] ∪ q[u]).
Axiom Equality_laws_image_09: forall (S T V: Type) (s: Ensemble S) (t: Ensemble T) (v: Ensemble V) (p: Ensemble (S*T)) (q: Ensemble (S*V)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ v) ∧ u ⊆ s ) ⇒((p ⊗ q)[u] = (p∼;(u◁q))).
Axiom Equality_laws_image_10: forall (S T W Z: Type) (s: Ensemble S) (t: Ensemble T) (w: Ensemble W) (z: Ensemble Z) (p: Ensemble (S*T)) (q: Ensemble (W*Z)) (u: Ensemble S) (v: Ensemble W), (p ∈ (s ↔ t) ∧ q ∈ (w ↔ z) ∧ u ⊆ s ∧ v ⊆ w) ⇒((p ∥ q)[u×v] = p[u] × q[v]).
Axiom Equality_laws_image_11: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (t ↔ u)) ⇒((id(s) ∥ q)[p] = (p;q)).
Axiom Equality_laws_image_12: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ u ⊆ s) ⇒((p ∪ q)[u] = p[u] ∪ q[u]).
Axiom Equality_laws_image_13: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ (p ▷ range(q)) = (q ▷ range(p))) ⇒((p ∩ q)[u] = (p[u]) ∩ (q[u])).
Axiom Equality_laws_image_14: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (u: Ensemble S), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ p∼ ∈ (t ⇸ s) ∧ q∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ (p ▷ range(q)) = (q ▷ range(p))) ⇒((p ∖ q)[u] = (p[u]) ∖ (q[u])).
Axiom Equality_laws_image_15: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (u: Ensemble S), (x ∈ s ∧ y ∈ t ∧ u ⊆ s ∧ x ∈ u) ⇒((Singleton (x↦y))[u]= (Singleton (y))).
Axiom Equality_laws_image_16: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (x: S) (y: T) (u: Ensemble S), (x ∈ s ∧ y ∈ t ∧ u ⊆ s ∧ x ∉ u) ⇒((Singleton (x↦y))[u]= ∅).
Axiom Equality_laws_image_17: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S), (r ∈ (s ↔ t) ∧ u ⊆ s ∧ (domain(r) ∩ u) = ∅) ⇒(r[u] = ∅).
Axiom Equality_laws_image_18: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ u ∩ v <> ∅) ⇒((u×t)[v] = t).
Axiom Equality_laws_image_19: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s ∧ u ∩ v = ∅) ⇒((u×t)[v] = ∅).
Axiom Equality_laws_image_20: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (r ∈ (s ↔ t) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∪ v] = r[u] ∪ r[v]).
Axiom Equality_laws_image_21: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S), (r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∩ v] = (r[u]) ∩ (r[v])).
Axiom Equality_laws_image_22: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S) (v: Ensemble S),(r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s) ∧ u ⊆ s ∧ v ⊆ s) ⇒(r[u ∖ v] = (r[u]) ∖ (r[v])).
Axiom Equality_laws_image_23: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)) (x: S), (f ∈ (s ⇸ t) ∧ x ∈ domain(f)) ⇒(exists applicable_f:(In (partial_function s t) f /\ In (domain f) x), f[(Singleton (x))] = (Singleton (app f x applicable_f))).
Axiom Equality_laws_image_24: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r[∅] = ∅).
Axiom Equality_laws_image_25: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r[domain(r)] = range(r)).
Axiom Equality_laws_image_26: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒(r∼[range(r)] = domain(r)).

Close Scope eB_scope.
