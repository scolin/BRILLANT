
Require Export Bfinite_subsets.

(* "Finitude" of a set *)

(* We will use "Finite" *)
Implicit Arguments Finite [U].
(* TODO: check the priority of these notations *)
Notation "'finite' s" := (Finite s) (at level 6, no associativity): eB_scope.

(* "Infinitude" of a set *)

Definition Infinite (S: Type) (s: Ensemble S) := ~(Finite s).
Implicit Arguments Infinite [S].
Notation "'infinite' s" := (Infinite s) (at level 6, no associativity): eB_scope.

(* Validity *)

Theorem valid_finite: forall (S: Type) (s: Ensemble S), Finite s <-> In (Power_finite s) s.
Proof.
intros S s.
split.

intros.
constructor; [ assumption | intuition ].

intros.
induction H; assumption.
Qed.

(* SC: the notations here make things more confusing than necessary, I would say *)
Theorem valid_infinite: forall (S: Type) (s: Ensemble S), Infinite s <-> ~(Finite s).
Proof.
intros S s.
split.

intros.
exact H.

intros.
assumption.
Qed.

(* Properties *)

(* TODO *)
