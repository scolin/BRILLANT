(* Library of misc. theorems, at the moment to test the integrability of libraries *)

Require Export Bnum_def.

Theorem test_bNAT_bINT_coercions: forall (n: bNAT), (exists z : Z, (exists i : bINT, z = n /\ z = i)).
Proof.
intros.
elim n.
simpl.
intros.
exists z0.
cut (MININT <= z0 <= MAXINT).
intros.
exists (interval_intro MININT MAXINT bINT_valid z0 H).
tauto.
unfold MININT in * |- *; unfold MAXINT in * |- *.
omega.
Qed.

Theorem all_bNAT_positive: forall (x:bNAT), x >= 0.
Proof.
intros.
elim x.
simpl.
intuition.
Qed.

(* Trying to see about empty datatypes *)
Require Export Infinite_sets.

Theorem empty_datatype: forall (x y: Z), x > y -> 
  (forall (interv_set:(Ensemble (interval x y))),
      Included _ interv_set (Empty_set _)
  ).
Proof.
intros.
unfold Included.
intros.
elim x0; intros.
absurd (x <= y).
intuition.
intuition.
Qed.


Theorem empty_set_datatype: forall (x y: Z), x > y -> 
  (forall (interv_set:(Ensemble (interval x y))),
      interv_set = (Empty_set _)
  ).
Proof.
intros.
apply Extensionality_Ensembles.
split.
apply empty_datatype; intuition.
apply Included_Empty.
Qed.
