 

Require Import Blib.

Theorem op:
forall nn yy zz, ( 
 (In (Power_finite1 BN1) yy) -> 
(zz = (Bmax (Union yy {= 0 =}))) -> 
(In BN1 nn)
  -> (
 ~ (~ (((Bmax {= zz, nn =}) = (Bmax (Union (Union yy {= nn =}) {= 0 =}))))) ) )
 .
intuition.
Qed.
 