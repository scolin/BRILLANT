(* Library of misc. theorems, at the moment to test the integrability of libraries *)

Require Export Bchapter3.

Theorem all_bN_positive: forall x, In BN x -> x >= 0.
Proof.
intros.
induction H; assumption.
Qed.

(* Trying to see about empty datatypes *)

Theorem empty_datatype: forall (x y: Z), x > y -> Included (interval x y) (Empty_set _).
Proof.
intros.
unfold Included.
intros.
elim H0; intros.
absurd (x <= y).
intuition.
intuition.
Qed.


Theorem empty_set_datatype: forall x y, x > y -> (interval x y)= (Empty_set _).
Proof.
intros.
apply Extensionality_Ensembles.
split.
apply empty_datatype; intuition.
apply Included_Empty.
Qed.
