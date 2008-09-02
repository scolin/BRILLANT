(* Library of definitions for the integer datatype *)

(* 
We use the definitions of integers of Coq. B natural numbers are a subset of
integers hence the focus on integers. *)
Require Export ZArith.

(* We demonstrate some of the axioms of the Bnum_def PhoX library to illustrate *)
Open Scope Z_scope.

(* The Z version involves more complicated stuff *)
Theorem nat001: forall n: N, N0 <> (Nsucc n).
intros.
case n.
discriminate.
intros; simpl; discriminate.
Qed.

Theorem nat002: forall (m n: N), Nsucc m = Nsucc n -> m = n. 
apply Nsucc_inj.
Qed.

Theorem int001: forall (m n: Z), Zsucc m = Zsucc n -> m = n.
apply Zsucc_inj.
Qed.

Theorem int002: forall (m n: Z), Zpred m = Zpred n -> m = n.
intros.
change (Zpos 1 + Zneg 1 + m = Zpos 1 + Zneg 1 + n) in |- *.
do 2 rewrite <- Zplus_assoc; do 2 rewrite (Zplus_comm (Zneg 1)).
unfold Zpred in H.
rewrite H.
reflexivity.
Qed.

Theorem int003: forall (n: Z), Zsucc n <> Zpred n.
intros.
unfold Zsucc; unfold Zpred.
omega.
Qed.

Theorem int004: forall (n: Z), Zpred (Zsucc n) = n.
intros.
unfold Zsucc; unfold Zpred.
ring.
Qed.

(* TODO: decide if the cardinal should be here or in Bset_def *)

Definition bZ:=Z.
Definition bN:=N.
Coercion Z_of_N:N >-> Z.

Inductive bZstar:Set :=
  bZstar_intro: forall (z:Z), z <> 0 -> bZstar.
Function Z_of_bZstar (x: bZstar): Z :=
match x with | bZstar_intro z z_nonzero => z end.
Coercion Z_of_bZstar: bZstar >-> Z.

Inductive bNstar: Set :=
  bNstar_intro: forall (n: N), n > 0 -> bNstar.
Function Z_of_bNstar (x: bNstar): Z :=
match x with | bNstar_intro n n_pos => n end.
Coercion Z_of_bNstar: bNstar >-> Z.

Definition MAXINT := 2147483647.
Definition MININT := -2147483648.

(* Advantage: we can not build inconsistent intervals. 
But do we want to detect inconsistent intervals, or just set them to the empty set ? 
Hmmm, the empty datatype does not exist, thus it is not possible to do something here.
*)
Inductive interval (x y: Z): Set :=
 interval_intro: x <= y -> forall (z: Z), x <=z /\ z <= y -> interval x y.

Definition bNAT:=interval 0 MAXINT.
Definition bINT:=interval MININT MAXINT.

Lemma bNAT_valid: 0 <= MAXINT.
unfold MAXINT; omega.
Qed.
Lemma bINT_valid: MININT <= MAXINT.
unfold MAXINT; unfold MININT; omega.
Qed.

Function Z_of_bNAT (x: bNAT): Z:=
match x with
| interval_intro bNAT_valid n b => n
end.

Function Z_of_bINT (x: bINT): Z:=
match x with
| interval_intro bINT_valid z b => z
end.

Coercion Z_of_bNAT: bNAT >-> Z.
Coercion Z_of_bINT: bINT >-> Z.

Theorem test: forall (n: bNAT), (exists z : Z, (exists i : bINT, z = n /\ z = i)).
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

Theorem houlala: forall (x:bNAT), x >= 0.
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
intros.
apply Extensionality_Ensembles.
split.
apply empty_datatype; intuition.
apply Included_Empty.
Qed.
