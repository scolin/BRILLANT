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

Require Import Bchapter2.
Require Import Bnaturals_iterate.
Require Import Bintegers_basics.
Require Import ZArith.

Open Local Scope nat_scope.

(**
  * Iterate of a relation
  *)

(**
  ** Iterate: definitions
  *)

Fixpoint iter (S: Type) (s: Ensemble S) (r: Ensemble (S*S)) (n: Z) {struct n} :=
  match n with
  | Z0 => id s
  | Zpos p => Bnaturals_iterate.iter s r (nat_of_P p)
  | Zneg p => Brelations.inverse (Bnaturals_iterate.iter s r (nat_of_P p))
  end.
Implicit Arguments iter [S].

