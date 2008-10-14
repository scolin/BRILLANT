
Require Export Bfunctions.
Require Export Bfixpoints.
Require Export Infinite_sets.

(* Add an element to a subset *)
Definition add (S: Type) (s: Ensemble S) := 
  lambda (times s (Power_set s)) (fun c => match c with | (u,x) => Union (Singleton u) x end).
Implicit Arguments add [S].

(* SC: I used the lambda notation because:
- add is supposed to be functional
- It makes sense for the lambda definitions to be defined with our lambda
This remark is also valid for genfin
*)

(* Genfin *)

Definition genfin (S: Type) (s: Ensemble S) :=
  lambda (Power_set (Power_set s)) (fun z => Union (Singleton (Empty_set S)) (image (add s) (times s z))).
Implicit Arguments genfin [S].

Theorem verif1: 
exists H:(In (partial_function (times {= 1, 2, 3 =} (Power_set {= 1, 2, 3 =})) (Power_set {= 1, 2, 3 =})) (add {= 1, 2, 3 =}) /\ 
               In (domain (add {= 1, 2, 3 =})) (3, {= 1 =})),
app (add {= 1, 2, 3 =}) (3, {= 1 =}) H = {= 1, 3 =}.
Proof.
assert (In (partial_function (times {= 1, 2, 3 =} (Power_set {= 1, 2, 3 =})) (Power_set {= 1, 2, 3 =})) (add {= 1, 2, 3 =}) /\ 
               In (domain (add {= 1, 2, 3 =})) (3, {= 1 =})).
split.
repeat constructor.
red; intros.
induction H.
constructor.
assumption.
induction x.
inversion H.
rewrite H0.
constructor.
red; intros.
induction H5.
induction H5; assumption.
induction H4.
apply H4; assumption.
intros.
inversion H; inversion H0.
rewrite H4; rewrite H8; reflexivity.
constructor.
exists ({= 3, 1 =}).
constructor.
constructor.
intuition.
constructor.
intuition.
reflexivity.
exists H.
symmetry.
apply identifying_app.
constructor.
constructor.
intuition.
constructor; intuition.
intuition.
Qed.

(* TODO: do some tactics for exists, app and lambda *)

(* finite *)

Definition Power_finite (S:Type) (s: Ensemble S) := Approximant S s.
Implicit Arguments Power_finite [S].
Notation "'FIN' ( x )" := (Power_finite x) (at level 6, no associativity): eB_scope.

(* finite1 *)

Definition Power_finite1 (U:Type) (A: Ensemble U) := Subtract (Ensemble U) (Power_finite A) (Empty_set U).
Implicit Arguments Power_finite1 [U].
Notation "'FIN1' ( x )" := (Power_finite1 x) (at level 6, no associativity): eB_scope.

(* Shorthand notation *)
Definition Bfinite (S:Type) (s: Ensemble S) := Bfix (Power_set s) (genfin s).
Definition Bfinite1 (S:Type) (s: Ensemble S) := Setminus (Bfinite S s) (Singleton (Empty_set S)).

(* Validity theorems *)

Theorem Bfinite_is_total: forall (S: Type) (s: Ensemble S),
  (In (total_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s)).
Proof.
intros S s.
repeat constructor.
intros z H.
induction H.
constructor; [ assumption | ].
rewrite H0.
constructor; intros z H1.
induction H1.
induction H1.
constructor; intros z H1.
contradiction.
inversion_clear H1.
induction x1.
induction H2.
inversion_clear H2.
rewrite H4; constructor; intros z H5.
inversion H5.
inversion H3; induction H2; assumption.
inversion H3.
induction H10; apply H10; assumption.
intros.
inversion H; inversion H0.
rewrite H4; rewrite H8; reflexivity.
apply Extensionality_Ensembles; unfold Same_set; split.
intros z H.
induction H; inversion H.
inversion H0.
assumption.
intros z H.
constructor.
exists (Union (Singleton (Empty_set S)) (image (add s) (times s z))).
constructor.
assumption.
reflexivity.
Qed.


Theorem Bfinite_included_Power_finite: forall (S: Type) (s: Ensemble S),
Included (Bfinite S s) (Power_finite s).
Proof.
intros S s.
intros x H.
assert (In (total_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s)).
apply Bfinite_is_total.

apply induction_principle with (Ensemble S) (Power_set s) (genfin s).
assumption.
assert (In (partial_function (Power_set (Power_set s)) (Power_set (Power_set s))) (genfin s) /\ In (domain (genfin s)) (Comprehension (fun x => In (Bfix (Power_set s) (genfin s)) x /\ In (Power_finite s) x))).
split.
induction H0; assumption.
constructor.
exists (Union (Singleton (Empty_set S)) (image (add s) (times s (Comprehension (fun x => In (Bfix (Power_set s) (genfin s)) x /\ In (Power_finite s) x))))).
constructor; [ | reflexivity ].
constructor; intros z H1.
induction H1.
apply (fix_included_in_its_base_set (Ensemble S) (Power_set s) (genfin s) H0).
assumption.
exists H1.
assert (app (genfin s) (Comprehension (fun x => (In (Bfix (Power_set s) (genfin s)) x /\ In (Power_finite s) x))) H1
 =   (Union (Singleton (Empty_set S)) (image (add s) (times s (Comprehension (fun x => In (Bfix (Power_set s) (genfin s)) x /\ In (Power_finite s) x)))))).
symmetry; apply identifying_app.
constructor.
inversion H0.
inversion H1.
rewrite <- H3; intuition.
reflexivity.
rewrite H2.
intros z H3.
induction H3.
induction H3.
constructor.
constructor.
constructor.
intros.
inversion H3.
apply H4.
assert (app (genfin s) y x0 = (Union (Singleton (Empty_set S)) (image (add s) (times s y)))).
inversion H1.
symmetry; apply identifying_app.
constructor.
inversion x0; inversion H0.
rewrite <- H10; assumption.
reflexivity.
rewrite H5; left; intuition.
constructor.
constructor.
red; intros; contradiction.
inversion H3.
induction x1.
induction H4.
inversion H4.
inversion H6.
constructor.
constructor.
constructor.
intros.
inversion H15.
apply H16.
assert (app (genfin s) y1 x2 = (Union (Singleton (Empty_set S)) (image (add s) (times s y1)))).
inversion H1.
inversion H17.
apply H20 with y1; [ apply app_trivial_property | ].
constructor.
inversion x2.
inversion H0.
rewrite <- H25; assumption.
reflexivity.
rewrite H17.
right.
rewrite H14.
red; apply image_intro with (a,b).
split.
constructor; [ assumption | ].
inversion H10.
inversion H18.
inversion H20.
apply H22; assumption.
constructor; [ assumption | reflexivity ].
constructor.
(* SC: an interesting difference between definitions of finite sets *)
assert (In b a \/ ~(In b a)); [ apply classic | ].
induction H15.
assert (Union b (Singleton a) = Union (Singleton a) b).
intuition.
assert (x0 = b).
rewrite H14.
rewrite <- H16; apply absorption_4.
red; intros.
induction H17; assumption.
rewrite H17.
inversion H10; inversion H19; assumption.
cut (x0 = (Add S b a)); intros.
rewrite H16.
constructor.
inversion H10; inversion H18; assumption.
assumption.
rewrite H14.
apply Extensionality_Ensembles; unfold Same_set; split.
red; intros.
induction H16.
right; assumption.
left; assumption.
red; intros.
induction H16.
right; assumption.
left; assumption.
inversion H13.
inversion H18.
rewrite H14.
red; intros.
induction H21.
induction H21; assumption.
apply H19; assumption.

constructor.
induction H.
assumption.
Qed.

(* SC: This proof alone show how much the Coq inductive definition of finite sets is easier
to manipulate than the B inductive definition *)
Theorem Power_finite_included_Bfinite: forall (S: Type) (s: Ensemble S),
Included (Power_finite s) (Bfinite S s).
Proof.
intros S s.
intros x H.
induction H.
generalize (Bfinite_is_total S s); intros.
induction H.

constructor; constructor.
intros.
induction H.
apply H.
assert (app (genfin s) y x = (Union (Singleton (Empty_set S)) (image (add s) (times s y)))).
symmetry; apply identifying_app.
constructor.
induction H1.
inversion x; rewrite <- H2; intuition.
reflexivity.
rewrite H2.
left; intuition.

constructor; constructor.
intros.
induction H3.
apply H3.
assert (app (genfin s) y x0 = (Union (Singleton (Empty_set S)) (image (add s) (times s y)))).
symmetry; apply identifying_app.
constructor.
induction H1.
inversion x0; rewrite <- H4; intuition.
reflexivity.
rewrite H4.
right.
red; apply image_intro with (x,A).
split.
constructor.
apply H0; right; intuition.
assert (Included A s).
red; intros; apply H0.
left; assumption.
generalize (IHFinite H5); intros.
induction H6.
inversion H6.
apply H7.
exists x0; assumption.
constructor.
constructor.
apply H0; right; intuition.
constructor; red; intros; apply H0.
left; assumption.
apply Extensionality_Ensembles; split.
red; intros.
induction H5.
right; assumption.
left; assumption.
red; intros.
induction H5.
right; assumption.
left; assumption.
Qed.

Theorem valid_Power_finite: forall (S: Type) (s: Ensemble S),
Power_finite s = Bfinite S s.
Proof.
intros S s.
apply (Extensionality_Ensembles _ (Power_finite s) (Bfinite S s)); split.
apply Power_finite_included_Bfinite.
apply Bfinite_included_Power_finite.
Qed.

Theorem valid_Power_finite1: forall (S: Type) (s: Ensemble S),
Power_finite1 s = Bfinite1 S s.
Proof.
intros S s.
apply (Extensionality_Ensembles _ (Power_finite1 s) (Bfinite1 S s)); split.

red; intros.
induction H.
constructor.
apply Power_finite_included_Bfinite; assumption.
intuition.

red; intros.
induction H.
constructor.
apply Bfinite_included_Power_finite; assumption.
intuition.
Qed.

(* Union *)

(* TODO Theorem Union001: forall (U: Type) (A: Ensemble U) (x: U), ((Union A) x) = (exists B:Ensemble U, B x). *)
(* Inter *)

(* TODO Theorem Inter001: forall (U: Type) (A: Ensemble U) (x: U), ((Inter A) x = /\B:A (B x)). *)
(* part *)

(* finite *)

(* These theorems were untyped and commented out in BPhoX. There also
seem to have been some confusion between being finite and being a set
of finite parts. To study and correct: TODO
Theorem finite001: forall (X Y: Power_finite U), In (Ensemble U) (Power_finite U) (Union X Y).

Theorem finite002: forall (X: Ensemble (Ensemble U)) (Y: Power_finite U), Included X Y -> Power_finite U X.

Theorem finite003: forall (X: Power_finite U) (Y: Ensemble U), Power_finite (Intersection X Y).

*)

(* finite1 *)

(* SC: Same remark as for part1002 *)
Theorem finite1001: forall (U: Type) (A: Ensemble U), (Power_finite1 A) = Setminus (Power_finite A) (Singleton (Empty_set U)) .
Proof.
intros.
auto with sets.
Qed.

