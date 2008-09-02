(* Library of definitions for the integer datatype *)

(* 
We use the definitions of integers of Coq. B natural numbers are a subset of
integers hence the focus on integers. *)
Require Export ZArith.

(* We demonstrate some of the axioms of the Bnum_def PhoX library to illustrate *)
Open Scope Z_scope.

(* The Z version involves more complicated stuff *)
Theorem nat001: forall n: N, N0 <> (Nsucc n).
Proof.
intros.
case n.
discriminate.
intros; simpl; discriminate.
Qed.

Theorem nat002: forall (m n: N), Nsucc m = Nsucc n -> m = n. 
Proof.
apply Nsucc_inj.
Qed.

Theorem int001: forall (m n: Z), Zsucc m = Zsucc n -> m = n.
Proof.
apply Zsucc_inj.
Qed.

Theorem int002: forall (m n: Z), Zpred m = Zpred n -> m = n.
Proof.
intros.
change (Zpos 1 + Zneg 1 + m = Zpos 1 + Zneg 1 + n) in |- *.
do 2 rewrite <- Zplus_assoc; do 2 rewrite (Zplus_comm (Zneg 1)).
unfold Zpred in H.
rewrite H.
reflexivity.
Qed.

Theorem int003: forall (n: Z), Zsucc n <> Zpred n.
Proof.
intros.
unfold Zsucc; unfold Zpred.
omega.
Qed.

Theorem int004: forall (n: Z), Zpred (Zsucc n) = n.
Proof.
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

Inductive bNATstar: Set :=
  bNATstar_intro: forall (n: bNAT), n > 0 -> bNATstar.
Function Z_of_bNATstar (n: bNATstar): Z :=
match n with | bNATstar_intro m m_pos => Z_of_bNAT m end.
Coercion Z_of_bNATstar: bNATstar >-> Z.

Inductive bINTstar: Set :=
  bINTstar_intro: forall (n: bINT), 0 <> n -> bINTstar.
Function Z_of_bINTstar (n: bINTstar): Z :=
match n with | bINTstar_intro m m_nonzero => Z_of_bINT m end.
Coercion Z_of_bINTstar: bINTstar >-> Z.
