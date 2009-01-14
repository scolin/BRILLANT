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

Require Export Brelations.
Require Export Bnaturals_iterate.

Inductive refl_trans_closure (S: Type) (s: Ensemble S) (r: Ensemble (S*S)): Ensemble (Ensemble (S*S)) :=
  | rtc_init: refl_trans_closure S s r (id s)
  | rtc_comp: forall (q: Ensemble (S*S)), refl_trans_closure S s r q ->
      refl_trans_closure S s r (composition r q).

Inductive trans_closure (S: Type) (s: Ensemble S) (r: Ensemble (S*S)): Ensemble (Ensemble (S*S)) :=
  | tc_init: trans_closure S s r r
  | tc_comp: forall (q: Ensemble (S*S)), trans_closure S s r q ->
      trans_closure S s r (composition r q).
