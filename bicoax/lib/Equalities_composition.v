Require Export Bfunctions.

Open Scope eB_scope.

(* SC: it would be more interesting to have weaker versions of 01 and 02 *)
Theorem Equality_laws_compose_01: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U)(p: Ensemble (T*U)) (q: Ensemble (T*U)) (r: Ensemble (S*T)), (p ∈ (t ↔ u) ∧ q ∈ (t ↔ u) ∧  r ∈ (s ⤀ t) ∧ (r;p) = (r;q)) ⇒(p = q).
Proof.
intros S T U s t u p q r H.
decompose [and] H; clear H.
assert (Same_set (S*U) (composition r p) (composition r q)).
rewrite H1; intuition.
induction H.
induction H3.

apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H6.

induction x.
induction H0; induction H0.
generalize (H0 (a,b) H6); intros.
inversion H7.
generalize (H5 a H10); intros.
inversion H12.
assert (In (composition f X) (x,b)).
constructor; exists a; intuition.
generalize (H (x,b) H14); intros.
inversion H15.
inversion H17.
assert (x0=a).
induction H3.
apply H20 with x; intuition.
rewrite <- H20; intuition.

induction x.
induction H4; induction H4.
generalize (H4 (a,b) H6); intros.
inversion H7.
generalize (H5 a H10); intros.
inversion H12.
assert (In (composition f X) (x,b)).
constructor; exists a; intuition.
generalize (H2 (x,b) H14); intros.
inversion H15.
inversion H17.
assert (x0=a).
induction H3.
apply H20 with x; intuition.
rewrite <- H20; intuition.
Qed.

Theorem Equality_laws_compose_02: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U)(p: Ensemble (S*T)) (q: Ensemble (S*T)) (r: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ r∼ ∈ (u ⤀ t) ∧ (p;r) = (q;r)) ⇒(p = q).
Proof.
intros S T U s t u p q r H.
decompose [and] H; clear H.
assert (Same_set (S*U) (composition p r) (composition q r)).
rewrite H1; intuition.
induction H.
inversion_clear H3.

apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H8.

induction x.
induction H2; induction H2.
generalize (H2 (a,b) H8); intros.
inversion H3.
generalize (H7 b H12); intros.
inversion H13.
assert (In (composition X r) (a,x)).
inversion H14; constructor; exists b; intuition.
generalize (H (a,x) H15); intros.
inversion H16.
inversion H18.
assert (x0=b).
inversion H6.
apply H22 with x; [ constructor; intuition | intuition ].
rewrite <- H21; intuition.

induction x.
induction H5; induction H3.
generalize (H3 (a,b) H8); intros.
inversion H5.
generalize (H7 b H12); intros.
inversion H13.
assert (In (composition X r) (a,x)).
inversion H14; constructor; exists b; intuition.
generalize (H0 (a,x) H15); intros.
inversion H16.
inversion H18.
assert (x0=b).
inversion H6.
apply H22 with x; [ constructor; intuition | intuition ].
rewrite <- H21; intuition.
Qed.

Theorem Equality_laws_compose_03: forall (S T U V: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V) (p: Ensemble (T*U)) (q: Ensemble (U*V)) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ∧ p ∈ (t ↔ u) ∧ q ∈ (u ↔ v)) ⇒((r;(p;q)) = ((r;p);q)).
Proof.
intros S T U V s t u v p q r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
inversion H4.
constructor; exists x0; split; [ constructor; exists x; intuition | intuition ].

induction H0.
inversion H0.
induction H1.
inversion H1.
inversion H4.
constructor; exists x0; split; [ intuition | constructor; exists x; intuition ].
Qed.

(* TODO: I weakened the hypotheses here and it still works *)
Theorem Equality_laws_compose_04: forall (S T: Type) (v: Ensemble T) (r: Ensemble (S*T)),((r;id(v)) = r ▷ v).
Proof.
intros S T v r.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.

induction H.
inversion H.
induction H0.
inversion H1.
inversion H4.
constructor; [ rewrite <- H5; assumption | assumption ].

induction H.
constructor; exists y.
split; [ assumption | constructor; [ constructor; assumption | reflexivity ]].
Qed.

(* TODO: same as above *)
Theorem Equality_laws_compose_05: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ⇒ (r;id(t)) = r).
Proof.
intros S T s t r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
rewrite <- H6; assumption.

induction x.
constructor; exists b.
split; [ assumption | ].
constructor.
repeat (induction H).
generalize (H (a,b) H0); intros H1; inversion H1; constructor; assumption.
reflexivity.
Qed.

Theorem Equality_laws_compose_06: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (T*U)) (r: Ensemble (S*T)) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t ∧ p ∈ (t ↔ u)) ⇒((r;(v ◁ p)) = ((r ▷ v);p )).
Proof.
intros S T U s t u p r v H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
constructor; exists x.
split; [ constructor; intuition | assumption ].

induction H0.
inversion H0.
induction H1.
inversion H1.
constructor; exists x.
split; [ assumption | constructor; assumption ].
Qed.

Theorem Equality_laws_compose_07: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (r: Ensemble (S*T)) (p: Ensemble (T*U)) (w: Ensemble U), (r ∈ (s ↔ t) ∧ p ∈ (t ↔ u) ∧ w ⊆ u) ⇒((r;(p ▷ w)) = (r;p) ▷ w ).
Proof.
intros S T U s t u r p w H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
constructor; [ constructor; exists x; intuition | assumption ].

induction H0.
inversion H0.
inversion H3.
constructor; exists x0.
split; [ intuition | constructor; intuition ].
Qed.

Theorem Equality_laws_compose_08: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (T*U)) (r: Ensemble (S*T)) (v: Ensemble T), (r ∈ (s ↔ t) ∧ v ⊆ t ∧ p ∈ (t ↔ u)) ⇒(r;(v ⩤ p)) = ((r ⩥ v);p).
Proof.
intros S T U s t u p r v H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
constructor; exists x.
split; [ constructor; intuition | assumption ].

induction H0.
inversion H0.
induction H1.
inversion H1.
constructor; exists x.
split; [ assumption | constructor; assumption ].
Qed.

Theorem Equality_laws_compose_09: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (r: Ensemble (S*T)) (p: Ensemble (T*U)) (w: Ensemble U), (r ∈ (s ↔ t) ∧ p ∈ (t ↔ u) ∧ w ⊆ u) ⇒((r;(p ⩥ w)) = (r;p) ⩥ w ).
Proof.
intros S T U s t u r p w H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
constructor; [ constructor; exists x; intuition | assumption ].

induction H0.
inversion H0.
inversion H3.
constructor; exists x0.
split; [ intuition | constructor; intuition ].
Qed.

Theorem Equality_laws_compose_10: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (f: Ensemble (S*T)) (p: Ensemble (T*U)) (q: Ensemble (T*U)), (f ∈ (s ⇸ t) ∧ p ∈ (t ↔ u) ∧ q ∈ (t ↔ u)) ⇒((f;(p ⥷ q)) = (f;p) ⥷ (f;q) ).
Proof.
intros S T U s t u f p q H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
induction H4.
constructor.
left.
split.
constructor; exists x; intuition.
intros H6; apply (proj2 H4).
induction H6; inversion H6.
constructor; exists c.
inversion H7.
inversion H9.
assert (x=x2).
decompose [and] H.
induction H14.
apply H14 with a; intuition.
assert (In (domain q) x); [ constructor; exists x1; rewrite H12; intuition | ].
induction H4; contradiction.
constructor.
right.
constructor; exists x; intuition.

induction H0.
induction H0.
induction H0.
inversion H0.
inversion H3.
constructor; exists x0.
split; [ intuition | constructor ].
left.
split; [ intuition | ].
intros H6; apply H1.
constructor; exists y.
constructor; exists x0.
split; [ intuition | ].
induction H6.
inversion H6.
assert (In (domain (composition f q)) x).
constructor; exists x0.
constructor; exists a0; intuition.
contradiction.
induction H0.
inversion H0.
constructor; exists x0.
split; [ intuition | constructor; right; intuition ].
Qed.

Theorem Equality_laws_compose_11: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (r: Ensemble (S*T)) (p: Ensemble (T*U)) (q: Ensemble (T*U)), (r ∈ (s ↔ t) ∧ p ∈ (t ↔ u) ∧ q ∈ (t ↔ u)) ⇒((r;(p ∪ q)) = (r;p) ∪ (r;q) ).
Proof.
intros S T U s t u r p q H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
left; constructor; exists x; intuition.
right; constructor; exists x; intuition.

induction H0; induction H0; inversion H0; constructor; exists x.
split; [ intuition | left; intuition ].
split; [ intuition | right; intuition ].
Qed.

Theorem Equality_laws_compose_12: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (f: Ensemble (S*T)) (p: Ensemble (T*U)) (q: Ensemble (T*U)), (f ∈ (s ⇸ t) ∧ p ∈ (t ↔ u) ∧ q ∈ (t ↔ u)) ⇒((f;(p ∩ q)) = (f;p) ∩ (f;q) ).
Proof.
intros S T U s t u f p q H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
inversion H2.
split; constructor; exists x; intuition.

induction H0.
decompose [and] H.
induction H4.
inversion H0; inversion H1.
inversion H6; inversion H8.
assert ((a,c) = (a0,c0)).
rewrite H7; rewrite H9; reflexivity.
injection H12; intros.
assert (x0 = x1).
apply H4 with a.
intuition.
rewrite H14; intuition.
constructor; exists x0.
split; [ intuition | ].
split; [ intuition | rewrite H15; rewrite H13; intuition ].
Qed.

Theorem Equality_laws_compose_13: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (f: Ensemble (S*T)) (p: Ensemble (T*U)) (q: Ensemble (T*U)), (f ∈ (s ⇸ t) ∧ p ∈ (t ↔ u) ∧ q ∈ (t ↔ u)) ⇒((f;(p ∖ q)) = (f;p) ∖ (f;q) ).
Proof.
intros S T U s t u f p q H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
inversion H0.
induction H1.
induction H2.
split.
constructor; exists x; intuition.
intros H4; apply H3.
inversion H4.
inversion H6.
assert (x=x0).
decompose [and] H.
induction H11.
apply H11 with a; intuition.
rewrite H9; intuition.

induction H0.
induction H0.
inversion H0.
constructor; exists x.
split; [ intuition | ].
constructor.
intuition.
intros H3; apply H1.
constructor; exists x; intuition.
Qed.

(* TODO: probably a few typing errors in the BBook (type of x  *)
Theorem Equality_laws_compose_14: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (x: T) (y: U) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ∧ x ∈ t ∧ y ∈ u) ⇒((composition r (Singleton (x↦y)) = r∼[(Singleton x)] × (Singleton y))).
Proof.
intros S T U s t u x y r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros z H0.

inversion H0.
inversion H1.
induction H3.
inversion H4.
constructor.
compute; apply image_intro with x0.
split; [ intuition | constructor; assumption ].
intuition.

induction H0.
inversion H1.
induction H0.
induction H0.
inversion H0.
inversion H3.
constructor; exists x0.
intuition.
Qed.

Theorem Equality_laws_compose_15: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (T*U)) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ∧ p ∈ (t ↔ u) ∧ p = ∅) ⇒((r;p) = ∅).
Proof.
intros S T U s t u p r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

decompose [and] H.
induction H0.
inversion H0.
assert (In (Empty_set _) (x,c)).
rewrite <- H2; intuition.
contradiction.

contradiction.
Qed.

Theorem Equality_laws_compose_16: forall (S T V: Type) (s: Ensemble S) (t: Ensemble T) (v: Ensemble V) (r: Ensemble (S*T)) (u: Ensemble T), (r ∈ (s ↔ t) ∧ u ⊆ t) ⇒((r;(u × v)) = r∼[u] × v ).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_17: forall (S T U V: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V)(p: Ensemble (T*U)) (q: Ensemble (T*V)) (f: Ensemble (S*T)), (f ∈ (s ⇸ t) ∧ p ∈ (t ↔ u) ∧ q ∈ (t ↔ v) ) ⇒((f;(p ⊗ q)) = (f;p) ⊗ (f;q) ).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_18: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble S), (u ⊆ s ∧ r ∈ (s ↔ t) ) ⇒((id(u);r) = u ◁ r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_19: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ) ⇒((id(s);r) = r).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_20: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (r: Ensemble (T*S)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ) ⇒(((u ◁ p);r) = u ◁ (p;r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_21: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (r: Ensemble (T*U)) (v: Ensemble T), (p ∈ (s ↔ t) ∧ v ⊆ t ∧ r ∈ (t ↔ u) ) ⇒(((p ▷ v);r) = (p;(v ◁ r))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_22: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (p: Ensemble (S*T)) (r: Ensemble (T*S)) (u: Ensemble S), (u ⊆ s ∧ p ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ) ⇒(((u ⩤ p);r) = u ⩤ (p;r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_23: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (r: Ensemble (T*U)) (v: Ensemble T), (p ∈ (s ↔ t) ∧ v ⊆ t ∧ r ∈ (t ↔ u) ) ⇒(((p ⩥ v);r) = (p;(v ⩤ r))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_24: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (r: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ range(q) ⊆ domain(r)) ⇒(((p ⥷ q);r) = (p;r) ⥷ (q;r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_25: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (r: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u)) ⇒(((p ∪ q);r) = (p;r) ∪ (q;r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_26: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (r: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ r∼ ∈ (u ⇸ t)) ⇒(((p ∩ q);r) = (p;r) ∩ (q;r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_27: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (q: Ensemble (S*T)) (r: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ r∼ ∈ (u ⇸ t)) ⇒(((p ∖ q);r) = (p;r) ∖ (q;r)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_28: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (x: S) (y: T) (r: Ensemble (T*U)), (x ∈ s ∧ y ∈ t ∧ r ∈ (t ↔ u)) ⇒(((Singleton (x↦y));r )= ((Singleton x) × r[(Singleton y)])).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_29: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (p: Ensemble (S*T)) (r: Ensemble (T*U)), (p ∈ (s ↔ t) ∧ r ∈ (t ↔ u) ∧ p = ∅) ⇒((p;r) = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_30: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)) (u: Ensemble U) (v: Ensemble S), (v ⊆ s ∧ r ∈ (s ↔ t) ) ⇒(((u × v);r) = u × r[v]).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_31: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (f: Ensemble (S*T)), (f ∈ (s ⇸ t)) ⇒((f∼;f) = id(range(f)) ).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_32: forall (S T: Type) (s: Ensemble S) (t: Ensemble T) (r: Ensemble (S*T)), (r ∈ (s ↔ t) ∧ r∼ ∈ (t ⇸ s)) ⇒((r;r∼) = id(domain(r))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_33: forall (S: Type) (s: Ensemble S)(u: Ensemble S) (v: Ensemble S), (u ⊆ s ∧ v ⊆ s) ⇒((id(u);id(v)) =  id(u ∩ v)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_34: forall (S T U V W Z: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V) (w: Ensemble W) (z: Ensemble Z) (p: Ensemble (S*T)) (q: Ensemble (U*V)) (h: Ensemble (T*W)) (k: Ensemble (V*Z)), (p ∈ (s ↔ t) ∧ q ∈ (u ↔ v) ∧ h ∈ (t ↔ w) ∧ k ∈ (v ↔ z) ) ⇒(((p ∥ q);(h ∥ k)) = ((p;h) ∥ (q;k))).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_compose_35: forall (S T U V W: Type) (s: Ensemble S) (t: Ensemble T) (u: Ensemble U) (v: Ensemble V) (w: Ensemble W) (p: Ensemble (S*T)) (q: Ensemble (S*U)) (h: Ensemble (T*V)) (k: Ensemble (U*W)), (p ∈ (s ↔ t) ∧ q ∈ (s ↔ u) ∧ h ∈ (t ↔ v) ∧ k ∈ (u ↔ w)) ⇒(((p ⊗ q);(h ∥ k)) = (p;h) ⊗ (q;k)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
