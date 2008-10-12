
Require Export Bgeneralized_union_inter.
Require Export Bchapter2.

(* Least fixpoint *)

(* SC: Contrary to earlier constructs, we specify here the set over which the fixpoint is applied.
In earlier constructs, the property of the construct was independent enough from a given set that
it could be supplied in theorems' hypotheses. Here the fixpoint construction seem way more dependent
on it. Earlier tests of proving the validity of the definitions without this set failed because, roughly
told, the fixpoint property over a set was not necessarily for another set of the same datatype.
*)
Inductive Bfix (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
Bfix_intro: forall (x:S),
In (GenIntersection (Comprehension (fun x => 
(exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ (In (domain f) x)), Included (app f x applicable_f) x)))) x
 -> Bfix S s f x.
Implicit Arguments Bfix [S].

(* Greatest fixpoint *)

Inductive BFIX (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
BFIX_intro: forall (x:S),
In (GenUnion (Comprehension (fun x => 
(exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ (In (domain f) x)), Included x (app f x applicable_f))))) x
 -> BFIX S s f x.
Implicit Arguments BFIX [S].

(* Validity of definitions *)

(* TODO: move this in Bfunctions
SC: a very interesting theorem showing that the behaviour of a function does not depend on its domain and codomain *)
Theorem irrelevant_applicability: forall (S T: Type) (s s': Ensemble S) (t t': Ensemble T) (f: Ensemble (S*T)) (x: S)
(appli0: In (partial_function s t) f /\ In (domain f) x) (appli1: In (partial_function s' t') f /\ In (domain f) x),
 app f x appli0 = app f x appli1.
Proof.
intros S T s s' t t' f x appli0 appli1.
unfold app.
apply iota_ind.
intros.
apply iota_ind.
intros.
induction H.
induction H0.
apply H1; intuition.
induction H.
exists b.
split.
intuition.
intuition.
induction appli0; induction appli1.
induction H; induction H1.
induction H0.
induction H0.
exists x.
split.
intuition.
intros.
apply H4 with a; intuition.
Qed.



(* Validation of definitions *)

Theorem valid_Bfix: forall (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)),
  In (total_function (Power_set s) (Power_set s)) f ->
  Bfix s f = 
  GenIntersection (Comprehension (fun x => In (Power_set s) x /\ (exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x))).
Proof.
intros S s f H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
induction H0.
constructor.
intros y H1.
apply H0.
induction H1.
induction H2.
exists x0.
intros z H3.
apply H2; intuition.

induction H0.
constructor.
constructor.
intros y H1.
apply H0.
induction H1.
constructor.
inversion x0.
induction H.
rewrite <- H4; assumption.
exists x0.
intros x1 H2.
apply H1; assumption.
Qed.

Theorem valid_BFIX: forall (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)),
  In (total_function (Power_set s) (Power_set s)) f ->
  BFIX s f = 
  GenUnion (Comprehension (fun x => In (Power_set s) x /\ (exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable_f)))).
Proof.
intros S s f H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.

induction H0.
induction H0.
induction H0.
constructor.
exists x0.
induction H0.
induction H0.
split; [ | assumption ].
constructor.
inversion x1.
induction H.
rewrite <- H4; assumption.
exists x1.
intuition.

induction H0.
induction H0.
constructor.
constructor.
exists x0.
induction H0.
induction H0.
constructor; [ | assumption ].
induction H2.
exists x1.
intuition.
Qed.

(* Theorems *)

Theorem fixpoint_applicability: forall (S:Type) (s t: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)),
Included t s -> In (total_function (Power_set s) (Power_set s)) f -> In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t.
Proof.
intros S s t f H H0.
induction H0.
split; [ assumption | ].
rewrite H1.
constructor.
assumption.
Qed.


Theorem fix_lower_bound: forall (S:Type) (s t: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S))
  (total_f: (In (total_function (Power_set s) (Power_set s)) f)) (t_inc_s: (Included t s)), Included (app f t (fixpoint_applicability S s t f t_inc_s total_f)) t ->
  Included (Bfix s f) t.
Proof.
intros S s t f total_f t_inc_s H.

cut (In (Power_set1 (Power_set s)) (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x))); intros.
assert (Included (GenIntersection (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x))) t).
apply GenIntersection_lower_bound with s.
assumption.
assert (In (domain f) t).
inversion total_f.
rewrite H2.
constructor.
assumption.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t).
inversion total_f.
intuition.
exists H2.
assert (app f t H2 = app f t (fixpoint_applicability S s t f t_inc_s total_f)).
inversion H2.
induction H3.
apply H5 with t; apply app_trivial_property.
rewrite H3; assumption.
intros z H2; apply H1.
inversion H2.
assumption.
constructor.
constructor.
intros z H0.
induction H0.
constructor.
intros a H1.
inversion x.
induction H3.
inversion H3.
induction H2.
repeat (induction H2).
generalize (H2 (a0,x0) H4); intros.
inversion H6.
induction H9.
apply H9; assumption.
intros H0.
assert ((Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x)) = (Empty_set _)).
induction H0; reflexivity.
assert (In (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x)) t).
exists (fixpoint_applicability S s t f t_inc_s total_f).
assumption.
assert (In (Empty_set _) t).
rewrite <- H1; assumption.
contradiction.
Qed.

Theorem fix_greatest_lower_bound: forall (S:Type) (s v: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S))
  (total_f: (In (total_function (Power_set s) (Power_set s)) f)) (v_inc_s: (Included v s)), 
  (forall (t: Ensemble S), In (Power_set s) t /\ (exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t), Included (app f t applicable_f) t) -> Included v t) ->
  Included v (Bfix s f).
Proof.
intros S s v f H v_inc_s H0.

generalize (H0 (Bfix s f)).
intros H1.
apply H1.
split.
assert (Included s s); [ intuition | ].
constructor; apply fix_lower_bound with H H2.
inversion H.
repeat (induction H3).
assert (In X (s, app X s (fixpoint_applicability S s s X H2 H))).
apply app_trivial_property.
generalize (H3 (s, app X s (fixpoint_applicability S s s X H2 H)) H7); intros.
inversion H8.
inversion H12.
assumption.
assert (In (domain f) (Bfix s f)).
inversion H.
rewrite H3.
constructor; intros z H5.
induction H5.
induction H5.
apply H5.
assert (Included s s); [ intuition | ].
exists (fixpoint_applicability _ _ _ _ H6 H).
intros z H7.
repeat (induction H2).
assert (In X (s, app X s (fixpoint_applicability S s s X H6 H))).
apply app_trivial_property.
generalize (H2 (s, app X s (fixpoint_applicability S s s X H6 H)) H9); intros.
inversion H10.
inversion H14.
apply H15; assumption.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) (Bfix s f)).
inversion H; intuition.
exists H3.
assert (forall x, Included x (Bfix s f) -> exists applix:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applix) (Bfix s f)).

intros.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x).
split; [ intuition | ].
induction H.
assert (In (Power_set s) (Bfix s f)).
rewrite <- H5; intuition.
rewrite H5.
inversion H6; constructor.
apply inclusion_transitivity with (Bfix s f); assumption.
exists H5.
apply inclusion_transitivity with x; [ | assumption ].
assert (Included x (GenIntersection (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x)))).
intros z H6.
generalize (H4 z H6); intros.
induction H7; assumption.
intros z H7.
assert (forall a, In x a -> In () a).

assert (x=(Empty_set _) \/ x<>(Empty_set _)); [ apply classic | ].
induction H7.
rewrite H7.
intros z H8.



assert (Included (app f x H5) x).


eapply fix_lower_bound.


induction H3.
induction H5.

induction H4.


inversion H2.
inversion H4.

induction H5.
induction H2.


intros x H4.
constructor.
constructor.
intros.




assert (In ()

assert (In

exists (fixpoint_applicability _ _ _ _ H2 H).


*)
intros x H1.
constructor.
cut (In (Power_set1 (Power_set s)) (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x))); intros.
cut (Included v (GenIntersection (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x)))).
intros.
apply (GenIntersection_greatest_lower_bound _ _ _ _ H2 v_inc_s).
intros; apply H0.
split.
induction H4.
inversion x0.
induction H6.
inversion H6.
repeat (induction H5).
generalize (H5 (a,x1) H7).
intros.
inversion H9; assumption.
intuition.
assumption.
apply H0.
split.
constructor.
intros z H3.
inversion H3.
apply H4.
assert (Included s s); [ intuition | ].
exists (fixpoint_applicability _ _ _ _ H6 H).
intros a H7.





induction H5.

Theorem fixpoint_applicability: forall (S:Type) (s t: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)),
Included t s -> In (total_function (Power_set s) (Power_set s)) f -> In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t.




constructor; intros z H5.
induction H4.
inversion x0.

induction x0.

intuition.


assert (
apply GenIntersection_greatest_lower_bound

forall (S: Type) (u: Ensemble (Ensemble S)) (s v: Ensemble S),
 In (Power_set1 (Power_set s)) u -> Included v s ->
 (forall (t: Ensemble S), In u t -> Included v t) ->
 Included v (GenIntersection u).

apply H0.
split.
constructor; intros z H2.
induction H2.
inversion H2.
apply H3.



constructor.


inversion H2.
apply v_inc_s; assumption.
induction H2.
apply
induction H2.


