
Require Export Bfunctions.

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

