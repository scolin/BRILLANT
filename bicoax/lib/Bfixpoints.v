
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

assert (Included (GenIntersection (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x))) t).
apply GenIntersection_lower_bound.
assert (In (domain f) t).
inversion total_f.
rewrite H1.
constructor.
assumption.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t).
inversion total_f.
intuition.
exists H1.
assert (app f t H1 = app f t (fixpoint_applicability S s t f t_inc_s total_f)).
inversion H1.
induction H2.
apply H4 with t; apply app_trivial_property.
rewrite H2; assumption.
intros z H1; apply H0.
inversion H1.
assumption.
Qed.

(* SC: This definition is a transcription of the same theorem for "inter", but remember
that our definition of fix removes the need for t to be in "Power_set s", hence we remove
it also here in the transcription.  *)
Theorem fix_greatest_lower_bound: forall (S:Type) (s v: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S))
  (total_f: (In (total_function (Power_set s) (Power_set s)) f)) (v_inc_s: (Included v s)), 
  (forall (t: Ensemble S), (exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t), Included (app f t applicable_f) t) -> Included v t) ->
  Included v (Bfix s f).
Proof.
intros S s v f H v_inc_s H0.

cut (Included v (GenIntersection (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable_f) x)))).
intros.
intros x H2.
constructor; intuition.
apply (GenIntersection_greatest_lower_bound _ _ _ _ v_inc_s H0).
Qed.

Theorem FIX_upper_bound: forall (S:Type) (s t: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S))
  (total_f: (In (total_function (Power_set s) (Power_set s)) f)) (t_inc_s: (Included t s)), Included t (app f t (fixpoint_applicability S s t f t_inc_s total_f)) ->
  Included t (BFIX s f).
Proof.
intros S s t f total_f t_inc_s H.

assert (Included t (GenUnion (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable_f))))).
apply GenUnion_upper_bound.
assert (In (domain f) t).
inversion total_f.
rewrite H1.
constructor.
assumption.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t).
inversion total_f.
intuition.
exists H1.
assert (app f t H1 = app f t (fixpoint_applicability S s t f t_inc_s total_f)).
inversion H1.
induction H2.
apply H4 with t; apply app_trivial_property.
rewrite H2; assumption.
intros z H1; constructor.
apply H0; assumption.
Qed.

Theorem FIX_least_upper_bound: forall (S:Type) (s v: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S))
  (total_f: (In (total_function (Power_set s) (Power_set s)) f)) (v_inc_s: (Included v s)), 
  (forall (t: Ensemble S), (exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) t), Included t (app f t applicable_f)) -> Included t v) ->
  Included (BFIX s f) v.
Proof.
intros S s v f H v_inc_s H0.

cut (Included (GenUnion (Comprehension (fun x => exists applicable_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable_f)))) v).
intros.
intros x H2.
apply H1; induction H2; intuition.
apply (GenUnion_least_upper_bound _ _ _ _ v_inc_s H0).
Qed.

Theorem fix_Knaster_Tarski: forall (S:Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)), 
  In (total_function (Power_set s) (Power_set s)) f ->
  (forall (x y: Ensemble S), In (times (Power_set s) (Power_set s)) (x,y) /\ Included x y -> exists appli_x:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), exists appli_y:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) y), Included (app f x appli_x) (app f y appli_y)) ->
  exists appli_f:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) (Bfix s f)), (app f (Bfix s f) appli_f) = (Bfix s f).
Proof.
intros S s f H H0.
cut (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) (Bfix s f)); [ intros H1 | ].
exists H1.
apply Extensionality_Ensembles; unfold Same_set; split.

apply fix_greatest_lower_bound.
assumption.
assert (In f ((Bfix s f), app f (Bfix s f) H1)).
apply app_trivial_property.
inversion H1.
repeat (induction H3).
generalize (H3 ((Bfix s X), app X (Bfix s X) H1) H2); intros.
inversion H6.
intuition.
induction H10; assumption.
intros t H2.
induction H2.
apply inclusion_transitivity with (app f t x).
assert (Included (Bfix s f) t).
assert (Included t s).
inversion x.
induction H4.
inversion H4.
repeat (induction H3).
generalize (H3 (a,x0) H5); intros.
inversion H7.
induction H10; assumption.
apply fix_lower_bound with H H3.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ t (fixpoint_applicability S s t f H3 H) x).
assumption.
assert (In (times (Power_set s) (Power_set s)) ((Bfix s f), t)).
induction H1.
inversion x.
inversion H.
rewrite <- H8.
constructor; intuition.
assert (In (times (Power_set s) (Power_set s)) ((Bfix s f), t) /\ Included (Bfix s f) t); [ intuition | ].
generalize (H0 (Bfix s f) t H5); intros.
inversion H6.
inversion H7.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ (Bfix s f) H1 x0).
rewrite (irrelevant_applicability _ _ _ _ _ _ _ t x x1).
assumption.
assumption.
cut (Included (app f (Bfix s f) H1) s).
intros.
apply fix_lower_bound with H H2.
assert (In (times (Power_set s) (Power_set s)) (app f (Bfix s f) H1, Bfix s f) /\ Included (app f (Bfix s f) H1) (Bfix s f)).
split.
constructor.
constructor; assumption.
inversion H.
inversion H1.
rewrite <- H4; intuition.
(* TODO: Hmmm, optimize this part where we redo a previous proof step ? *)
apply fix_greatest_lower_bound.
assumption.
assumption.
intros.
induction H3.
apply inclusion_transitivity with (app f t x).
assert (In (times (Power_set s) (Power_set s)) (Bfix s f, t) /\ Included (Bfix s f) t).
split.
inversion H.
rewrite <- H5.
inversion x; inversion H1; constructor; assumption.
assert (Included t s).
inversion x.
assert (In (Power_set s) t).
inversion H.
rewrite <- H7; assumption.
induction H6; assumption.
apply fix_lower_bound with H H4.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ t (fixpoint_applicability S s t f H4 H) x).
assumption.
generalize (H0 (Bfix s f) t H4); intros.
inversion H5.
inversion H6.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ (Bfix s f) H1 x0).
rewrite (irrelevant_applicability _ _ _ _ _ _ _ t x x1).
assumption.
assumption.
generalize (H0 (app f (Bfix s f) H1) (Bfix s f) H3); intros.
inversion H4; inversion H5.
rewrite (irrelevant_applicability _ _ _ _ _ _ _ (app f (Bfix s f) H1)  (fixpoint_applicability S s (app f (Bfix s f) H1) f H2 H) x).
rewrite (irrelevant_applicability _ _ _ _ _ _ _ (Bfix s f) H1 x0).
assumption.
assert (In f ((Bfix s f), app f (Bfix s f) H1)).
apply app_trivial_property.
inversion H1.
repeat (induction H3).
generalize (H3 ((Bfix s X), app X (Bfix s X) H1) H2); intros.
inversion H6.
induction H10; assumption.
inversion H.
split; [ assumption | ].
rewrite H2.
constructor.
assert (Included s s); [ intuition | ].
apply fix_lower_bound with H H4.
assert (In f (s, app f s(fixpoint_applicability S s s f H4 H))).
apply app_trivial_property.
inversion H1.
repeat (induction H6).
generalize (H6 (s, app X s (fixpoint_applicability S s s X H4 H)) H5); intros.
inversion H9.
induction H13; assumption.
Qed.

   

