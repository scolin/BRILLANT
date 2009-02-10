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
