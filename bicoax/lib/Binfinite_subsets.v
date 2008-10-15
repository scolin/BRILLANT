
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

Theorem inexhaustible_infinite_sets: forall (S: Type) (s t: Ensemble S),
  Infinite s /\ In (Power_finite s) t -> Setminus s t <> (Empty_set S).
Proof.
intros S s t H.
induction H.
intros H1; apply H.
assert (Included s t).
assert (Same_set _ (Setminus s t) (Empty_set _)).
rewrite H1; intuition.
induction H2.
induction H0.
red; intros x H5.
assert (In t x \/ ~(In t x)); [ apply classic | ].
induction H6.
assumption.
assert (In (Setminus s t) x).
constructor; assumption.
generalize (H2 x H7); intros; contradiction.
apply Finite_downward_closed with t.
induction H0; assumption.
assumption.
Qed.

(* TODO *)
(* 
Theorem dedekind_half1: forall (S: Type) (s: Ensemble S),
  (exists f:(Ensemble (S*S)), In (total_injection s s) f /\ range f <> s) -> Infinite s.
Proof.
intros S s H.
intros H0.
generalize H.
apply all_not_not_ex.
intros f.
apply or_not_and.
apply imply_to_or.
intros.
intros H2; apply H2; clear H2.
induction H1.
induction H1; induction H2.
induction H0.

apply Extensionality_Ensembles; split.
red; intros x H0.
induction H0.
inversion H0.
repeat (induction H2).
generalize (H2 (x,b) H5); intros.
inversion H7; contradiction.
red; intros; contradiction.

apply Extensionality_Ensembles; split.
red; intros z H6.
induction H6.
inversion H6.
left.

Qed.
*)