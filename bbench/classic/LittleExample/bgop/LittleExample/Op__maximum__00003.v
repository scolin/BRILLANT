 

Require Import Blib.

Theorem op:
forall y, ( 
 (In (Power_finite1 BN1) y) -> 
(y <> Empty_set _)
  -> (
 (In (Power_finite1 BN1) y) ) )
 .
intuition.
Qed.
 