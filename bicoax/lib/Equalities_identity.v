Require Export Bfunctions.

Open Scope eB_scope.

Theorem Equality_laws_id_01: forall (S: Type) (u: Ensemble S) (v: Ensemble S), (id(u ∪ v) = id(u) ∪ id(v)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_id_02: forall (S: Type) (u: Ensemble S) (v: Ensemble S), (id(u ∩ v) = id(u) ∩ id(v)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_id_03: forall (S: Type) (u: Ensemble S) (v: Ensemble S), (id(u ∖ v) = id(u) ∖ id(v)).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_id_04: forall (S: Type) (x: S) (s: Ensemble S), (x ∈ s) ⇒(id((Singleton (x))) = (Singleton (x↦x)) ).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.

Theorem Equality_laws_id_05: forall (S: Type) (u: Ensemble S),(u = ∅) ⇒(id(u) = ∅).
Proof.
intros S T s t u r H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
Qed.


Close Scope eB_scope.
