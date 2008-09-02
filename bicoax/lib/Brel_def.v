(* Library of definitions about set relations *)

Require Export Bset_def.
Require Export Bprod_def.

Section Relations_definitions.

  Parameter U V: Type.

(* relation *)

(* def relation A B R = R subseteq (A times B). *)

(* domain *)

(* def dom R = \x \/y R (x,y). *)

(* range *)

(* def ran R = \y \/x R (x,y). *)

(* converse *)

(* def inv R = \c /\x,y (R (x,y) -> c = (y,x)). *)

(* composition *)

(* def rInfix R ";" S = \c /\x,y,z (R (x,y) & S (y,z) -> c = (x,z)). *)

(* identity *)

(* def id S = \c /\x:S c = (x,x).  *)

(* domain restriction *)

(* range restriction *)

(* domain subtraction *)

(* range subtraction *)

(* image *)

(* overwriting *)

End Relations_definitions.
