 

Require Import Blib.

Theorem op:
forall n y, ( 
 (In (Power_finite1 BN1) y) -> 
(In BN1 n)
  -> (
 (In (Power_finite1 BN1) (Union y {= n =})) ) )
 .
intuition.
Qed.
 