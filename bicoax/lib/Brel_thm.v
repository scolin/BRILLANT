(* Library of theorems about set relations *)

Require Export Brel_def.

(* SC: this one is interesting, as it requires an inversion step at the end *)
Theorem rel001: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (R: Ensemble (U*V)), In _ (rel _ _ A B) R -> In _ (rel _ _ B A) (inv _ _ R).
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

Theorem rel005: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (R: Ensemble (U*V)), In _ (rel _ _ A B) R -> Included _ (domain _ _ R) A.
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

Theorem rel006: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (R: Ensemble (U*V)), In _ (rel _ _ A B) R -> Included _ (range _ _ R) B.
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
