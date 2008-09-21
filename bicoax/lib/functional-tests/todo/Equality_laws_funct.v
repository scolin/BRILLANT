Require Import eBnotations.

Axiom Equality_laws_funct_01: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (x: Ensemble X),
(f ∈ (s ⤔ t) ∧ x ∈ domain(f)) ⇒(f∼(f(x)) = x).
Axiom Equality_laws_funct_02: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(p: Ensemble X) (q: Ensemble X) (x: Ensemble X),
(p ∈ (s ⇸ t) ∧ q ∈ (t ⇸ u) ∧ x ∈ domain(p;q)) ⇒((p;q)(x) = q(p(x))).
Axiom Equality_laws_funct_03: forall (U V W: Type)(s: Ensemble X)(x: Ensemble X),
(x ∈ s) ⇒(id(s)(x) = x).
Axiom Equality_laws_funct_04: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (u: Ensemble X) (x: Ensemble X),
(u ⊆ s ∧ f ∈ (s ⇸ t) ∧ x ∈ u ∩ domain(f)) ⇒((u ◁ f)(x) = f(x)).
Axiom Equality_laws_funct_05: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (v: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ v ⊆ t ∧ x ∈ f∼[v]) ⇒((f ▷ v)(x) = f(x)).
Axiom Equality_laws_funct_06: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (u: Ensemble X) (x: Ensemble X),
(u ⊆ s ∧ f ∈ (s ⇸ t) ∧ x ∈ domain(f)∖u) ⇒((u ⩤ f)(x) = f(x)).
Axiom Equality_laws_funct_07: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (v: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ v ⊆ t ∧ x ∈ domain(f) ∖ f∼[v]) ⇒((f ⩥ v)(x) = f(x)).
Axiom Equality_laws_funct_08: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)  ∧ x ∈ domain(f)∖domain(g)) ⇒((f ⥷ g)(x) = f(x)).
Axiom Equality_laws_funct_09: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)  ∧ x ∈ domain(g)) ⇒((f ⥷ g)(x) = g(x)).
Axiom Equality_laws_funct_10: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X)(f: Ensemble X) (g: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ u)  ∧ x ∈ domain(f) ∩ domain(g)) ⇒((f ⊗ g)(x) = f(x) ↦ g(x)).
Axiom Equality_laws_funct_11: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒(prj1(s,t)(x,y) = x).
Axiom Equality_laws_funct_12: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒(prj2(s,t)(x,y) = y).
Axiom Equality_laws_funct_13: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X) (u: Ensemble X),(v: Ensemble X)(f: Ensemble X) (g: Ensemble X) (x: Ensemble X) (y: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (u ⇸ v)  ∧ x ∈ domain(f) ∧ y ∈ domain(g)) ⇒((f ∥ g)(x,y) = f(x) ↦ g(y)).
Axiom Equality_laws_funct_14: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ⇸ t)  ∧ domain(g)◁f = domain(f)◁g ∧ x ∈ domain(f)) ⇒((f ∪ g)(x) = f(x)).
Axiom Equality_laws_funct_15: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(f: Ensemble X) (g: Ensemble X) (x: Ensemble X),
(f ∈ (s ⇸ t) ∧ g ∈ (s ↔ t)  ∧ x ∈ domain(f∖g)) ⇒((f ∖ g)(x) = f(x)).
Axiom Equality_laws_funct_16: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X),
(x ∈ s ∧ y ∈ t) ⇒((Singleton (x↦y))(x) = y).
Axiom Equality_laws_funct_17: forall (U V W: Type)(s: Ensemble X) (t: Ensemble X)(x: Ensemble X) (y: Ensemble X) (u: Ensemble X),
(u ⊆ s ∧ x ∈ u ∧ y ∈ t) ⇒((u×(Singleton (y)))(x) = y).
