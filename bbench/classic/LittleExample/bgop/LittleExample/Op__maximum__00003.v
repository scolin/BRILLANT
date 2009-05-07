 

Require Import Blib.

Theorem op:
forall yy, ( 
 (In (Power_finite1 BN1) yy) -> 
(yy <> Empty_set _)
  -> (
 (In (Power_finite1 BN1) yy) ) )
 .
intuition.
Qed.
 