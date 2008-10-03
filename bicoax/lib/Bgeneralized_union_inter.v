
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

(* The theorems of the section: TODO some *)

Axiom GenIntersection_QuantifiedIntersection: forall (U: Type) (u: Ensemble (Ensemble U)), GenIntersection u = QuantifiedIntersection u (fun y => y).

Axiom QuantifiedIntersection_GenIntersection: forall (S T: Type) (s: Ensemble (Ensemble S)) (f: Ensemble S -> Ensemble T), QuantifiedIntersection s f = GenIntersection (range (lambda  s f)).

Axiom GenUnion_QuantifiedUnion: forall (U: Type) (u: Ensemble (Ensemble U)), GenUnion u = QuantifiedUnion u (fun y => y).

Axiom QuantifiedUnion_GenUnion: forall (S T: Type) (s: Ensemble (Ensemble S)) (f: Ensemble S -> Ensemble T), QuantifiedUnion s f = GenUnion (range (lambda  s f)).

Axiom QuantifiedIntersection_QuantifiedUnion_assoc: forall (S T U: Type) (s: Ensemble S) (E: S -> Ensemble T) (F: T -> Ensemble U),
 (QuantifiedIntersection (QuantifiedUnion s E) F) =
 (QuantifiedIntersection s (fun x => (QuantifiedIntersection (E x) F))).

Axiom QuantifiedUnion_QuantifiedUnion_assoc: forall (S T U: Type) (s: Ensemble S) (E: S -> Ensemble T) (F: T -> Ensemble U),
 (QuantifiedUnion (QuantifiedUnion s E) F) =
 (QuantifiedUnion s (fun x => (QuantifiedUnion (E x) F))).

Axiom GenIntersection_QuantifiedUnion_assoc: forall (S T: Type) (s: Ensemble S) (E: S -> Ensemble (Ensemble T)),
  (GenIntersection (QuantifiedUnion s E)) = QuantifiedIntersection s (fun x => GenIntersection (E x)).

Axiom GenUnion_QuantifiedUnion_assoc: forall (S T: Type) (s: Ensemble S) (E: S -> Ensemble (Ensemble T)),
  (GenUnion (QuantifiedUnion s E)) = QuantifiedUnion s (fun x => GenUnion (E x)).

Axiom QuantifiedIntersection_Union_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  Union (QuantifiedIntersection s E) (QuantifiedIntersection t F) =
  QuantifiedIntersection (times s t) (fun c => match c with | (x,y) => Union (E x) (F y) end).

Axiom QuantifiedUnion_Intersection_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  Intersection (QuantifiedUnion s E) (QuantifiedUnion t F) =
  QuantifiedUnion (times s t) (fun c => match c with | (x,y) => Intersection (E x) (F y) end).

Axiom QuantifiedIntersection_times_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  times (QuantifiedIntersection s E) (QuantifiedIntersection t F) =
  QuantifiedIntersection (times s t) (fun c => match c with | (x,y) => times (E x) (F y) end).

Axiom QuantifiedUnion_times_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  times (QuantifiedUnion s E) (QuantifiedUnion t F) =
  QuantifiedUnion (times s t) (fun c => match c with | (x,y) => times (E x) (F y) end).

Theorem GenIntersection_Singleton: forall (S: Type) (a: Ensemble S), GenIntersection (Singleton a) = a.
Proof.
intros S a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
apply H; intuition.
constructor.
intros y H0.
induction H0.
intuition.
Qed.

Theorem GenUnion_Singleton: forall (S: Type) (a: Ensemble S), GenUnion (Singleton a) = a.
Proof.
intros S a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
intuition.
constructor.
exists a.
intuition.
Qed.

Theorem GenIntersection_Doubleton: forall (S: Type) (a b: Ensemble S), GenIntersection (Union (Singleton a) (Singleton b)) = Intersection a b.
Proof.
intros S a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
intuition.
induction H.
constructor.
intros y H1; repeat (induction H1); intuition.
Qed.

Theorem GenUnion_Doubleton: forall (S: Type) (a b: Ensemble S), GenUnion (Union (Singleton a) (Singleton b)) = Union a b.
Proof.
intros S a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
left; intuition.
right; intuition.
constructor.
induction H.
exists a; intuition.
exists b; intuition.
Qed.

Theorem GenIntersection_Union: forall (S: Type) (a b: Ensemble (Ensemble S)), In (Power_set1 (Power_set (Full_set S))) a -> In (Power_set1 (Power_set (Full_set S))) b -> GenIntersection (Union a b) = Intersection (GenIntersection a) (GenIntersection b).
Proof.
intros S a b H H0.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H1.
induction H1.
repeat (induction H).
repeat (induction H0).


Qed.


Theorem GenUnion_Union: forall (S: Type) (a: Ensemble S), GenIntersection (Singleton a) = a.

Theorem GenIntersection_Union2: forall (S: Type) (a: Ensemble S), GenIntersection (Singleton a) = a.

Theorem GenUnion_Union2: forall (S: Type) (a: Ensemble S), GenIntersection (Singleton a) = a.
