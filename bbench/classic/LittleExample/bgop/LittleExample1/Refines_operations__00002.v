 

Require Import Blib.

Theorem op:
forall n y z, ( 
 (In (Power_finite1 BN1) y) -> 
(z = (Bmax (Union y {= 0 =}))) -> 
(In BN1 n)
  -> (
 (In BN1 n) ) )
 .
intuition.
Qed.
 