(*
    Copyright (c) 2008 Samuel Colin

    This file is distributed under the terms of the
    GNU Lesser General Public License Version 2.1

    I made an exception here wrt the rest of BiCoax so as its content can
    be integrated into Coq.
*)

Require Export Arith.

(* This part shall go into Peano.v *)

(** Exponentiation *)

Fixpoint exp (m n:nat) {struct n} : nat :=
  match n with
  | O => 1
  | S p => m * (m ^ p)
  end
where "m ^ n" := (exp m n) : nat_scope.

Hint Resolve (f_equal2 exp): core v62.

Lemma exp_n_O : forall n:nat, 1 = n ^ 0.
Proof.
  induction n; simpl in |- *; auto.
Qed.
Hint Resolve exp_n_O: core v62.

Lemma exp_n_Sm : forall n m:nat, n * m + n = n * S m.
Proof.
  intros; induction n as [| p H]; simpl in |- *; auto.
  destruct H; rewrite <- plus_n_Sm; apply (f_equal S).
  pattern m at 1 3 in |- *; elim m; simpl in |- *; auto.
Qed.
Hint Resolve exp_n_Sm: core v62.

(* This part shall go into Arith/Exp.v *)

Open Local Scope nat_scope.

Implicit Types m n p : nat.

(** ** Zero property *)

Lemma exp_0_r : forall n, n ^ 0 = 1.
Proof.
  intro; symmetry  in |- *; apply exp_n_O.
Qed.

Lemma exp_0_l : forall n, n > 0 -> 0 ^ n = 0.
Proof.
  intros; induction n as [| p H0].
  absurd (0 > 0); [ apply gt_irrefl | assumption ].
  simpl in |- *; reflexivity.
Qed.

(** ** 1 properties *)

Lemma exp_1_l : forall n, 1 ^ n = 1.
Proof.
  intros; induction n as [| p H].
  apply exp_0_r.
  simpl in |- *; rewrite plus_0_r; assumption.
Qed.
Hint Resolve exp_1_l: arith v62.

Lemma exp_1_r : forall n, n ^ 1 = n.
Proof.
  simpl; apply mult_1_r.
Qed.
Hint Resolve exp_1_r: arith v62.

(** ** Distributivity *)

Lemma exp_plus_distr_l : forall n m p, n ^ (m + p) = n ^ m * n ^ p.
Proof.
  intros n m p.
  induction m.
  rewrite plus_0_l; rewrite exp_0_r; rewrite mult_1_l; reflexivity.
  simpl; rewrite IHm; auto with arith.
Qed.

Lemma exp_plus_distr_r : forall n m p, (n * m) ^ p = n ^ p * m ^ p.
Proof.
  intros n m p.
  induction p.
  do 3 rewrite exp_0_r; auto with arith.
  simpl; rewrite IHp.
  rewrite mult_assoc with (n * n^p) m (m^p).
  rewrite mult_assoc_reverse with n (n^p) m.
  rewrite mult_comm with (n^p) m.
  rewrite mult_assoc with n m (n^p).
  auto with arith.
Qed.

(** ** Associativity *)

Lemma exp_assoc : forall n m p, n ^ (m * p) = (n ^ m) ^ p.
Proof.
  intros; induction m; intros; simpl in |- *.
  symmetry; apply exp_1_l.
  rewrite exp_plus_distr_r.
  rewrite exp_plus_distr_l.
  rewrite IHm.
  reflexivity.
Qed.
Hint Resolve exp_assoc: arith v62.


