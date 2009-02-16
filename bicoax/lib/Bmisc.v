(*
    Copyright (c) 2008 Samuel Colin

    This file is part of BiCoax.

    BiCoax is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    BiCoax is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with BiCoax.  If not, see <http://www.gnu.org/licenses/>.
*)

(* Library of misc. theorems, at the moment to test the integrability of libraries *)

Require Import Bchapter2.
Require Import Constructive_sets.
Require Import Bchapter3.
Require Import ZArith.

Open Local Scope Z_scope.

Theorem all_bN_positive: forall x, In BN x -> x >= 0.
Proof.
intros.
induction H; assumption.
Qed.

(* Trying to see about empty datatypes *)

Theorem empty_datatype: forall (x y: Z), x > y -> Included (interval x y) (Empty_set _).
Proof.
intros.
unfold Included.
intros.
elim H0; intros.
absurd (x <= y).
intuition.
intuition.
Qed.


Theorem empty_set_datatype: forall x y, x > y -> (interval x y)= (Empty_set _).
Proof.
intros.
apply Extensionality_Ensembles.
split.
apply empty_datatype; intuition.
apply Included_Empty.
Qed.

(**
  An example of proof obligations resolutions for the following well-known "toy" B
  project (displayed here with a mix of Unicode and ASCII characters):

MACHINE LittleExample
VARIABLES y
INVARIANT y ∈  FIN1(ℕ1)
INITIALISATION y := ∅
OPERATIONS
  read(n) =
     PRE n  ∈ ℕ1
     THEN y :=y ∪{n}
     END;
m <-- maximum =
     PRE  y /= ∅
     THEN m :=max(y)
     END

REFINEMENT LittleExample1
REFINES LittleExample
VARIABLES z
INVARIANT z = max(y ∪ {0})
INITIALISATION z :=0
OPERATIONS
  read(n) =
     PRE n  ∈ ℕ1
     THEN z :=max({z,n})
     END;
m <-- maximum =
     PRE z /= 0
     THEN m :=z
     END
  *)

(*
Theorem LittleExample_init: In (Power_Finite BN1) (Empty_set _).

Theorem LittleExample_Op_read: forall n y,
  In (Power_Finite BN1) y /\ In BN1 n -> In (Power_Finite BN1) (Union y (Singleton n)).

Theorem LittleExample_Op_maximum: forall y,
  In (Power_Finite BN1) y /\ y <> (Empty_set _) -> In (Power_Finite BN1) y.

Theorem LittleExample1_init: ~~(0 = Bmax (Union (Empty_set _) (Singleton 0))).

Theorem LittleExample1_Op_read: forall y z n,
  In (Power_Finite BN1) y /\ z = Bmax (Union y (Singleton 0))
  /\ In BN1 n
->
  In BN1 n /\
  ~~((Bmax ({= z, n =})) = Bmax (Union (Union y (Singleton n)) (Singleton 0))).

Theorem LittleExample1_Op_maximum: forall y z m,
  In (Power_Finite BN1) y /\ z = Bmax (Union y (Singleton 0))
  /\ y <> (Empty_set _)
-> z <> 0 /\
  ~~(z = Bmax (Union y (Singleton 0)) /\ Bmax y = z).
*)



