(* Library of definitions about set relations *)

Require Export Bset.

(* Here we depart from Coq's definitions in Relations_1, because it is not general enough:
in Relations_1, Relation is defined upon two arguments of the same datatype, while in
general it is not the case (see {0 -> true, 1 -> false, 2 -> true} for instance. *)

(* relation *)
Definition rel := fun U V:Type => fun A: Ensemble U => fun B: Ensemble V => Power_set (times A B).
Implicit Arguments rel [U V].


(* We *must* keep the form "one argument -> Prop" because in B, Relations are sets too *)

(* domain *)

Definition domain := fun U V:Type => fun R: (Ensemble (U * V)) => fun x: U => exists y:V, R (x,y).
Implicit Arguments domain [U V].

(* range *)

Definition range := fun U V:Type => fun R: (Ensemble (U * V)) => fun y: V => exists x:U, R (x,y).
Implicit Arguments range [U V].

(* converse *)

Definition inv := fun U V:Type => fun R: (Ensemble (U * V)) => fun (p: V * U) => In R (snd p, fst p).
Implicit Arguments inv [U V].

(* composition *)
Definition composition (U V W: Type) (R: Ensemble (U * V)) (S: Ensemble (V * W)) :=
  fun (p: U * W) => forall (x: V), In R (fst p,x) /\ In S (x, snd p).
Implicit Arguments composition [U V W].

(* identity: see Bset *)

(* domain restriction: TODO *)

(* range restriction: TODO *)

(* domain subtraction: TODO *)

(* range subtraction: TODO *)

(* image: TODO *)

(* overwriting: TODO *)

(* Library of theorems about set relations *)


(* SC: this one is interesting, as it requires an inversion step at the end *)
Theorem rel001: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (R: Ensemble (U*V)), In (rel A B) R -> In (rel B A) (inv R).
Proof.
intros.
compute in H.
induction H.
compute in H.
compute; constructor; compute.
intros.
induction x.
generalize (H (b,a) H0).
intros.
inversion H1.
constructor; intuition.
Qed.

Theorem rel005: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (R: Ensemble (U*V)), In (rel A B) R -> Included (domain R) A.
Proof.
intros.
induction H.
compute in H |- *.
intros.
elim H0; intros.
generalize (H (x,x0) H1).
intros.
inversion H2.
intuition.
Qed.

Theorem rel006: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (R: Ensemble (U*V)), In (rel A B) R -> Included (range R) B.
Proof.
intros.
induction H.
compute in H |- *.
intros.
elim H0; intros.
generalize (H (x0,x) H1).
intros.
inversion H2.
intuition.
Qed.

(* TODO: well-foundedness. The following commented claims from bphox seem a bit rushed :-P
The well-foundedness theorems of Coq seem general enough to deal directly with it
*)

(*
claim rel00 /\R (well.founded R -> /\X (\/x X x -> \/x (X x & /\y (X y -> ~ R (y,x))))).
*)

(*
claim rel007 /\A,B,C /\R:(relation A B) /\S:(relation B C) (relation A C) (R ; S).
*)

(* lexical order is well founded

claim rel008 /\R,S (well.founded R -> well.founded S -> well.founded (lexical.order R S)).
*)
