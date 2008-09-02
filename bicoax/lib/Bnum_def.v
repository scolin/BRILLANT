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

Definition MAXINT := 2147483647.
Definition MININT := -2147483648.

Inductive interval (x y: Z): Z -> Set :=
 interval_intro: x <= y -> forall (z:Z), (x <= z /\ z <= y) -> interval x y z.

Definition machin := (interval 1 MAXINT).
Definition truc := (interval MININT MAXINT).

Theorem inclusion_machin_truc: forall (z: Z), machin z -> truc z.
intros.
elim H; intros.
split.
unfold MININT in * |- *; unfold MAXINT in * |- *.
omega.
unfold MININT in * |- *; unfold MAXINT in * |- *.
omega.
Qed.
