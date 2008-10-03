
Require Export Bfunctions.

(* Generalized Intersection *)

Inductive GenIntersection (U:Type) (u: Ensemble (Ensemble U)): Ensemble U :=
  GenIntersection_intro: forall (x:U), (forall (y:Ensemble U), In u y -> In y x) -> GenIntersection U u x.
Implicit Arguments GenIntersection [U].
Notation "'inter' u" := (GenIntersection u) (at level 6, no associativity): eB_scope.

(* Quantified Intersection *)

Inductive QuantifiedIntersection (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)): Ensemble T :=
  QuantifiedIntersection_intro: forall (y: T),  (forall (x:S), In s x -> In (f x) y) -> QuantifiedIntersection S T s f y.
Implicit Arguments QuantifiedIntersection [S T].
Notation "⋂ x · ( K | E )" := (QuantifiedIntersection (fun x => K) (fun x => E)) (at level 200, no associativity): eB_scope.

(* Generalized Union *)

Inductive GenUnion (U:Type) (u: Ensemble (Ensemble U)): Ensemble U :=
  GenUnion_intro: forall (x: U), (exists y, In u y /\ In y x) -> GenUnion U u x.
Implicit Arguments GenUnion [U].
Notation "'union' u" := (GenUnion u) (at level 6, no associativity): eB_scope.

(* Quantified Union *)
Inductive QuantifiedUnion (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)): Ensemble T :=
  QuantifiedUnion_intro: forall (y: T),  (exists x, In s x /\ In (f x) y) -> QuantifiedUnion S T s f y.
Implicit Arguments QuantifiedUnion [S T].
Notation "⋃ x · ( K | E )" := (QuantifiedIntersection (fun x => K) (fun x => E)) (at level 200, no associativity): eB_scope.

(* Validity of generalized intersection and union *)

Theorem valid_GenIntersection: forall (U: Type) (s: Ensemble U) (u: Ensemble (Ensemble U)),
In (Power_set1 (Power_set s)) u ->
GenIntersection u = (Comprehension (fun x => In s x /\ (forall (y:Ensemble U), In u y -> In y x))).
Proof.
intros U s u H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
constructor; [ | intuition ].
repeat (induction H).
cut (X <> (Empty_set _)).
intros.
generalize (not_empty_Inhabited _ X H2); intros H3.
induction H3.
cut (Included x0 s); intros y.
intuition.
intros.
generalize (H x0 H3); intros.
induction H5.
apply H5; intuition.
intros H2; apply H1.
intuition.
induction H0.
constructor.
intuition.
Qed.

(* TODO: check that these hypotheses match the BBook *)
Theorem valid_QuantifiedIntersection: forall (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)) (t: Ensemble T),
(forall (x: S), In s x -> Included (f x) t) -> (exists x, In s x) ->
QuantifiedIntersection s f = (Comprehension (fun y => In t y /\ (forall (x:S), In s x -> In (f x) y))).
Proof.
intros S T s f t H H0.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H1.
induction H1.
constructor; [ | intuition ].
induction H0.
generalize (H x H0); intros H2.
generalize (H1 x H0); intros H3.
generalize (H2 y H3); intuition.
induction H1.
constructor.
intuition.
Qed.

Theorem valid_GenUnion: forall (U: Type) (s: Ensemble U) (u: Ensemble (Ensemble U)),
In (Power_set (Power_set s)) u ->
GenUnion u = (Comprehension (fun x => In s x /\ (exists y:(Ensemble U), In u y /\ In y x))).
Proof.
intros U s u H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
induction H0.
repeat (induction H).
constructor.
generalize (H x0 (proj1 H0)); intros.
repeat (induction H1).
apply H1; intuition.
exists x0; intuition.
induction H0.
constructor.
intuition.
Qed.

Theorem valid_QuantifiedUnion: forall (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)) (t: Ensemble T),
(forall (x: S), In s x -> Included (f x) t) ->
QuantifiedUnion s f = (Comprehension (fun y => In t y /\ (exists x:S, In s x /\ In (f x) y))).
Proof.
intros S T s f t H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
constructor.
induction H0.
generalize (H x (proj1 H0)); intuition.
intuition.
induction H0.
constructor.
intuition.
Qed.

