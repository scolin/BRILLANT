
Require Export Bfunctions.

(* Generalized Union *)

Definition GenUnion (U:Type) (A: Ensemble (Ensemble U)): Ensemble U :=
  fun x: U => exists y:Ensemble U, In A y /\ In y x.

(* Generalized Intersection *)

Definition GenIntersection (U:Type) (A: Ensemble (Ensemble U)): Ensemble U :=
  fun x: U => forall (y:Ensemble U), In A y -> In y x.

(* Quantified Union *)

Definition QuantifiedUnion (U:Type) (P: U -> Prop) (E: U -> Ensemble U): Ensemble U :=
  fun x:U => exists y:U, P y /\ In (E y) x.

(* Quantified Intersection *)

Definition QuantifiedIntersection (U:Type) (P: U -> Prop) (E: U -> Ensemble U): Ensemble U :=
  fun x:U => forall y:U, P y -> In (E y) x.

(* Least fixpoint *)

Definition Bfix (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
  GenIntersection S (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable) x).

(* Greatest fixpoint *)

Definition BFIX (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
  GenUnion S (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable)).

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
  | (z, genfined) => In (Power_set (Power_set s)) z /\ genfined = (Union (Empty_set _) (Image (add S s) (times s z)))
end.


Require Export Infinite_sets.
(* finite *)

Definition Power_finite (U:Type) (A: Ensemble U) := Approximant U A.
Implicit Arguments Power_finite [U].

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
Definition BN:Ensemble Z:= fun x:Z => x >=0.
Definition BN1:Ensemble Z:= fun x:Z => x > 0.

Definition interval (x y:Z): Ensemble Z := fun z:Z => x <= z /\ z <= y.

Definition BConcreteIntegers: Ensemble Z:=interval MININT MAXINT.
Definition BConcreteNaturals: Ensemble Z:=interval 0 MAXINT.
Definition BConcreteNaturals1: Ensemble Z:=
  fun x:Z => (interval 0 MAXINT x) /\ x <> 0.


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
