 

Require Import Blib.

Theorem op:
forall y z, ( 
 (In (Power_finite1 BN1) y) -> 
(z = (Bmax (Union y {= 0 =}))) -> 
(y <> Empty_set _)
  -> (
 (z <> 0) ) )
 .
intuition.
Qed.
 