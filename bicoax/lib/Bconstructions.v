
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

(* Least fixpoint *)

Definition Bfix (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
  GenIntersection (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable) x).

(* Greatest fixpoint *)

Definition BFIX (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
  GenUnion (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable)).

(* Add an element to a subset *)

Definition add (S: Type) (s: Ensemble S): Ensemble ((S*(Ensemble S))*(Ensemble S)) :=
fun C:((S*(Ensemble S))*(Ensemble S))  =>
match C with
  | ((u,x), uplusx) =>  In (times s (Power_set s)) (u,x) /\ uplusx = (Union (Singleton u) x)
end.

(* Genfin *)

Definition genfin (S: Type) (s: Ensemble S): Ensemble ((Ensemble (Ensemble S)) * (Ensemble (Ensemble S))) :=
fun C:((Ensemble (Ensemble S)) * (Ensemble (Ensemble S))) =>
match C with
  | (z, genfined) => In (Power_set (Power_set s)) z /\ genfined = (Union (Empty_set _) (image (add S s) (times s z)))
end.


Require Export Infinite_sets.
(* finite *)

Definition Power_finite (U:Type) (A: Ensemble U) := Approximant U A.
Implicit Arguments Power_finite [U].
Notation "'FIN' ( x )" := (Power_finite x) (at level 6, no associativity): eB_scope.

(* TODO
Theorem coqfinite_is_Bfinite: forall (S:Type) (s: Ensemble S), 
Power_finite s = Bfix (Ensemble S) (Power_set s) (genfin S s).
*)

(* Example time, again:
Theorem easyagain: forall (U: Type) (A: Ensemble U), Included (Power_finite A) (Power_set A).
Proof.
intros.
unfold Included.
unfold Power_finite.
compute.
intros.
elim H; intros.
constructor.
tauto.
Qed.
*)

(* finite1 *)

Definition Power_finite1 (U:Type) (A: Ensemble U) := Subtract (Ensemble U) (Power_finite A) (Empty_set U).
Implicit Arguments Power_finite1 [U].
Notation "'FIN1' ( x )" := (Power_finite1 x) (at level 6, no associativity): eB_scope.

(* Union *)

(* TODO Theorem Union001: forall (U: Type) (A: Ensemble U) (x: U), ((Union A) x) = (exists B:Ensemble U, B x). *)
(* Inter *)

(* TODO Theorem Inter001: forall (U: Type) (A: Ensemble U) (x: U), ((Inter A) x = /\B:A (B x)). *)
(* part *)

(* finite *)

(* These theorems were untyped and commented out in BPhoX. There also
seem to have been some confusion between being finite and being a set
of finite parts. To study and correct: TODO
Theorem finite001: forall (X Y: Power_finite U), In (Ensemble U) (Power_finite U) (Union X Y).

Theorem finite002: forall (X: Ensemble (Ensemble U)) (Y: Power_finite U), Included X Y -> Power_finite U X.

Theorem finite003: forall (X: Power_finite U) (Y: Ensemble U), Power_finite (Intersection X Y).

*)

(* finite1 *)

(* SC: Same remark as for part1002 *)
Theorem finite1001: forall (U: Type) (A: Ensemble U), (Power_finite1 A) = Setminus (Power_finite A) (Singleton (Empty_set U)) .
Proof.
intros.
auto with sets.
Qed.

(* finite and infinite predicates *)

(* Natural numbers: we depart from B definitions a lot here *)
(* TODO: find a Coq way to "prove" Coq's use of integers is equivalent to the set-based
definition of B integers *)

(* We define the basic sets of B *)
Require Export Bdatatypes.
Definition BBOOL := Full_set bool.

Definition BZ:=Full_set Z.
Notation "'ℤ'" := BZ (at level 6): eB_scope.

Definition BN:Ensemble Z:= fun x:Z => x >=0.
Notation "'ℕ'" := BN (at level 6): eB_scope.

Definition BN1:Ensemble Z:= fun x:Z => x > 0.
Notation "'ℕ1'" := BN1 (at level 6): eB_scope. (* or ℕ₁ *)

Definition interval (x y:Z): Ensemble Z := fun z:Z => x <= z /\ z <= y.
Notation "x ‥ y" := (interval x y) (at level 41, no associativity): eB_scope.

Definition BConcreteIntegers: Ensemble Z:=interval MININT MAXINT.
Notation "'INT'" := BConcreteIntegers (at level 6): eB_scope.

Definition BConcreteNaturals: Ensemble Z:=interval 0 MAXINT.
Notation "'NAT'" := BConcreteNaturals (at level 6): eB_scope.

Definition BConcreteNaturals1: Ensemble Z:=
  fun x:Z => (interval 0 MAXINT x) /\ x <> 0.
Notation "'NAT1'" := BConcreteNaturals1 (at level 6): eB_scope.

(* minimum *)
(* maximum *)
(* Recursive functions *)
(* natural arithmetics *)
(* Iterate of a relation *)
(* cardinal of a finite set *)
(* transitive closure of a relation *)

(* Integers *)

(* Sequences *)
Require Export Bsequences.

(* Trees *)
(* Require Export Btrees. *)

(* Labelled trees *)
(* Require Export Blabelled_trees. *)

(* Binary trees *)
(* Require Export Bbinary_trees. *)

(* Well-founded relations *)
(* Require Export Bwell_founded. *)
