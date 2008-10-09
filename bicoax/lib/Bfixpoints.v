
Require Export Bgeneralized_union_inter.
(* Require Export Bchapter2. *)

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
(* SC: there is also the irrelevance of the proof of partiality TODO *)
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


induction H0.


induction x.

apply t_inc_s.
apply H.


induction H0.

intuition.


induction H2.

intros z H3.
apply H3.



exists f.

intuition.


constructor.
constructor.
constructor.
intros z H2.
inversion H1.
inversion x1.
inversion total_f.
assert (In (Power_set s) x0).
rewrite <- H7; intuition.
induction H9.
apply H9; assumption.
induction H0.
inversion total_f.
assert (In (Power_set s) (Empty_set S)).
constructor.
intuition.
generalize (H0  (Empty_set S)).
intros.
intros H6.
assert (In (Empty_set S) x).
apply H5.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) (Empty_set S)).
split.
intuition.
rewrite H2; intuition.
exists H7.
intros z H8.


intros x H0.
induction H0.
apply H.
induction H0.
apply H0.
assert (In (domain f) (app f t (fixpoint_applicability S s t f t_inc_s total_f))).
inversion total_f.
rewrite H2.
constructor.
intros z H4.
apply t_inc_s; apply H; assumption.
assert (In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) (app f t (fixpoint_applicability S s t f t_inc_s total_f))).
inversion total_f; intuition.
exists H2.
intros z H3.
assert (In (range f) (app f (app f t (fixpoint_applicability S s t f t_inc_s total_f)) H2)).
constructor.
exists (app f t (fixpoint_applicability S s t f t_inc_s total_f)).
apply app_trivial_property.
inversion H4.
inversion H5.





unfold app in H8.
Check iota_ind.
generalize iota_ind H8.

apply H0.

induction H8.

intuition.

induction H6.

constructor.

exists

apply H5.

intros H1.
induction H1.
induction H0.
assert (forall (y: Ensemble S), In (Empty_set _) y -> False).
intros; contradiction.
eapply H1.


contradiction.




apply (GenIntersection_lower_bound S s s H0).



generalize (H0 (app f (app f t (fixpoint_applicability S s t f t_inc_s total_f)) H2)).
intros.



Qed.
*)


