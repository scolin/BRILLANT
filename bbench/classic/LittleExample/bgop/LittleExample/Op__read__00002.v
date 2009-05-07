 

Require Import Blib.

Theorem op:
forall nn yy, ( 
 (In (Power_finite1 BN1) yy) -> 
(In BN1 nn)
  -> (
 (In (Power_finite1 BN1) (Union yy {= nn =})) ) )
 .
intuition.
Qed.
 