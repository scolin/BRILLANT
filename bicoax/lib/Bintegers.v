

(* We define the basic sets of B *)
Require Export Bnaturals.

(* We redefine naturals upon integers for usability purposes *)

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

Definition BZ:=Full_set Z.
Notation "'ℤ'" := BZ (at level 6): eB_scope.

Definition BConcreteIntegers: Ensemble Z:=interval MININT MAXINT.
Notation "'INT'" := BConcreteIntegers (at level 6): eB_scope.

