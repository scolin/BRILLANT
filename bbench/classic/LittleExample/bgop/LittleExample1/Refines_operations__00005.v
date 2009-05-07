 

Require Import Blib.

Theorem op:
forall yy zz, ( 
 (In (Power_finite1 BN1) yy) -> 
(zz = (Bmax (Union yy {= 0 =}))) -> 
(yy <> Empty_set _)
  -> (
 ~ (~ (((zz = (Bmax (Union yy {= 0 =}))) /\ ((Bmax yy) = zz)))) ) )
 .
intuition.
Qed.
 