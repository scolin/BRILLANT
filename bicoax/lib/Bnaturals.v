
Require Export Bdatatypes.
Require Export Binfinite_subsets.

(* Natural numbers: we depart from B definitions a lot here *)
(* TODO: find a Coq way to "prove" Coq's use of integers is equivalent to the set-based
definition of B integers *)

(* We define the basic sets of B *)

Definition BN:Ensemble Z:= fun x:Z => x >=0.
Notation "'ℕ'" := BN (at level 6): eB_scope.

Definition BN1:Ensemble Z:= fun x:Z => x > 0.
Notation "'ℕ1'" := BN1 (at level 6): eB_scope. (* or ℕ₁ *)

Definition interval (x y:Z): Ensemble Z := fun z:Z => x <= z /\ z <= y.
Notation "x ‥ y" := (interval x y) (at level 41, no associativity): eB_scope.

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

