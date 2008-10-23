
Require Export Bdatatypes.
Require Export Binfinite_subsets.

(* Natural numbers *)

Inductive BN: Ensemble Z :=
  NATURAL_intro: forall (x: Z), x >= 0 -> BN x.
Notation "'ℕ'" := BN (at level 6): eB_scope.

Inductive BN1: Ensemble Z :=
  NATURAL1_intro: forall (x: Z), x > 0 -> BN1 x.
Notation "'ℕ1'" := BN1 (at level 6): eB_scope. (* or ℕ₁ *)

Inductive interval (x y:Z): Ensemble Z :=
  interval_intro: forall (z: Z), x <= z -> z <= y -> interval x y z.
Notation "x ‥ y" := (interval x y) (at level 41, no associativity): eB_scope.

Inductive BConcreteNaturals: Ensemble Z :=
  NAT_intro: forall (x: Z), 0 <= x -> x <= MAXINT -> BConcreteNaturals x.
Notation "'NAT'" := BConcreteNaturals (at level 6): eB_scope.

Inductive BConcreteNaturals1: Ensemble Z :=
  NAT1_intro: forall (x: Z), 0 < x -> x <= MAXINT -> BConcreteNaturals1 x.
Notation "'NAT1'" := BConcreteNaturals1 (at level 6): eB_scope.

(* B definitions of natural numbers *)

Definition BBook_zero := Setminus BIG BIG.

(* TODO: move this theorem in Bbasic ? *)
Theorem inhabited_BIG: inhabited BIG_type.
Proof.
assert (Inhabited _ (Setminus BIG (Empty_set _))).
apply make_new_approximant.
apply SET_6.
constructor.
left.
red; intros; contradiction.
induction H.
induction H.
exact (inhabits x).
Qed.

Definition BBook_succ :=
  lambda (Power_finite BIG)
    (fun n => Union (Singleton (Bchoice _ inhabited_BIG (Setminus BIG n))) n).

Definition genat :=
  lambda (Power_set (Power_finite BIG))
  (fun s => Union (Singleton BBook_zero) (image BBook_succ s)).

Definition BBook_N := Bfix (Power_finite BIG) genat.



(* minimum *)
(* maximum *)
(* Recursive functions *)
(* natural arithmetics *)
(* Iterate of a relation *)
(* cardinal of a finite set *)
(* transitive closure of a relation *)

