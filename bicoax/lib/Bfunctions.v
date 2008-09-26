(* Library about definitions for functions *)

Require Export Brelations.

(* TODO: try also for a "à la BBook" definition:
s +-> t == {r | r : s <-> t /\ (r~;r) <: id(t)}
*)

Inductive partial_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  partial_fun_intro : forall (f: Ensemble (U*V)),
    In (relation A B) f
  -> (forall (x: U) (y: V), In f (x,y) -> (forall (z: V), In f (x,z) -> y=z))
  -> partial_function U V A B f.
Implicit Arguments partial_function [U V].
Notation "x ⇸ y" := (partial_function x y) (at level 66, right associativity): eB_scope.

(* This one is similar (the type seems different but deep down it is the same) *)
Definition partial_function2 (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (   In (relation A B) f
  /\ forall (x: U) (y: V), In f (x,y) -> (forall (z: V), In f (x,z) -> y=z)).
Implicit Arguments partial_function2 [U V].

Definition partial_injection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (   In (partial_function A B) f
  /\ forall (x z: U) (y:V), In f (x,y) -> In f (z,y) -> x=z).
Implicit Arguments partial_injection [U V].
Notation "x ⤔ y" := (partial_injection x y) (at level 66, right associativity): eB_scope.

(* TODO: check if additional (In B y) hypotheses are needed. I think not, because
f's use of the A and B sets is set when stating it is a partial function/relation over those
sets *)
Definition partial_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (   In (partial_function A B) f
  /\ forall (y:V), exists x:U, In f (x,y)).
Implicit Arguments partial_surjection [U V].
Notation "x ⤀ y" := (partial_surjection x y) (at level 66, right associativity): eB_scope.

Definition partial_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_injection A B) f /\ In (partial_surjection A B) f).
Implicit Arguments partial_bijection [U V].
Notation "x ⤗ y" := (partial_bijection x y) (at level 66, right associativity): eB_scope.

Definition total_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (  In (partial_function A B) f
   /\ domain f = A).
Implicit Arguments total_function [U V].
Notation "x → y" := (total_function x y) (at level 66, right associativity): eB_scope.

Definition total_injection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_injection A B) f /\ In (total_function A B) f).
Implicit Arguments total_injection [U V].
Notation "x ↣ y" := (total_injection x y) (at level 66, right associativity): eB_scope.

Definition total_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_surjection A B) f /\ In (total_function A B) f).
Implicit Arguments total_surjection [U V].
Notation "x ↠ y" := (total_surjection x y) (at level 66, right associativity): eB_scope.

Definition total_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_bijection A B) f /\ In (total_function A B) f).
Implicit Arguments total_bijection [U V].
Notation "x ⤖ y" := (total_bijection x y) (at level 66, right associativity): eB_scope.

(* TODO: pretty-printing of functions
def Infix[5.0] A "+->" B = partial.function A B.
def Infix[5.0] A ">+>" B = partial.injective A B.
def Infix[5.0] A "+->>" B = partial.surjective A B.
def Infix[5.0] A ">+>>" B = partial.bijective A B.
def Infix[5.0] A "-->" B = total.function A B.
def Infix[5.0] A ">->" B = total.injective A B.
def Infix[5.0] A "-->>" B = total.surjective A B.
def Infix[5.0] A ">-->>" B = total.bijective A B.
*)

(* Inhabited V (fun x : V => In B x /\ (forall y : V, In B y -> x = y)) *)

Theorem non_empty_partial_function_is_uniquely_inhabited: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
  forall (f: Ensemble (U*V)) (x: U),
  In (partial_function A B) f -> In (domain f) x ->
  Inhabited V (fun y : V => f (x,y) /\ (forall z : V, f (x,z) -> z = y)).
Proof.
intros.
inversion H.
inversion H1.
inversion H0.
induction H6.
constructor 1 with (x0).
split.
intuition.
intros.
apply H2 with x.
intuition.
intuition.
Qed.

Definition Inhabitation: forall (V: Type) (P:V -> Prop), Inhabited V P -> inhabited V.
Proof.
intros.
cut (ex (fun y => P y)).
intros.
elim H0.
intros.
constructor 1.
apply x.
elim H.
intros.
exists x; intuition.
Qed.

Definition nepfiui:=non_empty_partial_function_is_uniquely_inhabited.

Theorem unique_image:  forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
  forall (f: Ensemble (U*V)) (x: U),
  In (partial_function A B) f -> In (domain f) x -> forall (y:V), In f (x,y) -> unique (fun y => f (x,y)) y.
Proof.
intros.
split.
intuition.
induction H.
intros; apply H2 with x; intuition.
Qed.

Definition codomain_unique_inhabitation: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
  forall (f: Ensemble (U*V)) (x: U),
  In (partial_function A B) f /\ In (domain f) x ->
   inhabited V.
Proof.
intros.
apply Inhabitation with (fun y : V => f (x,y) /\ (forall z : V, f (x,z) -> z = y)).
apply non_empty_partial_function_is_uniquely_inhabited with A B; intuition.
Qed.

(* This definition of app is more restrictive than the "app" of bphox:
  - You must give a proof that the given relation is a partial function
  - You must give a proof that the given element inhabits the domain (implying that the domain is non-empty, btw)
  This corresponds exactly to the definition of function application of the BBook.
  It will probably be a bit more cumbersome to use but the right theorems and a few tactics should alleviate
  this problem elegantly.
*)

Definition app (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U)
  (applicability: In (partial_function A B) f /\ In (domain f) x) :=
  iota V
     (codomain_unique_inhabitation U V A B f x applicability)
     (fun y:V => f (x,y)).
Implicit Arguments app [U V A B].

Inductive app_property (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U) (P: V -> Prop): Prop :=
  app_intro:
  forall (applicability: In (partial_function A B) f /\ In (domain f) x),
   (P (@app U V A B f x applicability)) -> 
   app_property U V A B f x P.

Theorem identifying_app: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x:U)
  (applicable: In (partial_function A B) f /\ In (domain f) x),
  forall (y:V), In f (x,y) -> y = (app f x applicable).
Proof.
intros.
unfold app.
elim applicable; intros.
induction H0.
apply (iota_ind V (codomain_unique_inhabitation U V A B f x applicable) (fun y0:V => f(x,y0))).
intros.
elim H3; intros.
symmetry; apply H5.
intuition.
exists y.
split.
intuition.
firstorder.
Qed.

Theorem fun001: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (f: Ensemble (U*V)) (x: U)
  (applicable: In (partial_function A B) f /\ In (domain f) x),
  exists! y, In B y /\ y = (app f x applicable).
Proof.
intros.
exists (app f x applicable).
split.
 split; [ | reflexivity ].
 unfold app.
 apply (iota_ind V (codomain_unique_inhabitation U V A B f x applicable) (fun y0:V => f (x,y0))).
 induction applicable.
 repeat (induction H).
 intros.
 induction H2.
 generalize (H (x,b) H2).
 intros.
 inversion H4; intuition.
 induction applicable.
 induction H.
 induction H.
 compute in H.
 repeat (induction H0).
 exists x.
 apply unique_image with A B.
 constructor.
 constructor.
 exact H.
 exact H1.
 constructor; exists x; assumption.
 intuition.
 firstorder.
Qed.

(* Library about theorems for functions *)

Theorem application_in_codomain: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U)
(applicable: In (partial_function A B) f /\ In (domain f) x),
In B (app f x applicable).
intros.
elim applicable; intros.
repeat (induction H).
repeat (induction H0).
replace (app X a applicable) with x.
generalize (H (a,x) H0); intros.
inversion H2; assumption.
apply H1 with a.
intuition.
unfold app; apply (iota_ind V (codomain_unique_inhabitation U V A B X a applicable) (fun y0:V => X (a,y0))).
firstorder.
exists x.
firstorder.
Qed.

Theorem app_trivial_property:  forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U)
(applicable: In (partial_function A B) f /\ In (domain f) x),
In f (x, app f x applicable).
intros.
elim applicable; intros.
unfold app; apply (iota_ind V (codomain_unique_inhabitation U V A B f x applicable) (fun y0:V => f (x,y0))).
intros.
induction H1; assumption.
repeat (induction H0).
induction H.
exists x.
split; [ assumption | ].
intros.
apply H1 with a; intuition.
Qed.

Theorem composition_is_partial: forall (U V W: Type) (A: Ensemble U)  (B: Ensemble V) (C: Ensemble W) f g,
 In (partial_function A B) f -> In (partial_function B C) g -> In (partial_function A C) (composition f g).
intros.
repeat constructor.
repeat (induction H; induction H0).
intros x H3.
induction x.
inversion H3.
inversion H5.
generalize (H (a,x) (proj1 H7)); intros.
generalize (H0 (x,b) (proj2 H7)); intros.
inversion H8; inversion H9; constructor; intuition.
intros.
repeat (induction H; induction H0).
inversion H1; inversion H2.
inversion H6.
inversion H9.
cut (x1= x0); intros.
apply H4 with x0.
intuition.
rewrite <- H13; intuition.
apply H3 with x; intuition.
Qed.

Theorem composition_domain: forall (U V W: Type) (A: Ensemble U)  (B: Ensemble V) (C: Ensemble W) (f: Ensemble (U*V)) (g: Ensemble (V*W)) (x: U),
(exists H:(In (partial_function A B) f /\ In (domain f) x), In (domain g) (app f x H)) -> In (domain (composition f g)) x.
intros.
induction H.
constructor.
inversion H.
inversion H0.
exists x1.
constructor.
exists (app f x x0).
split; [ apply app_trivial_property | intuition ].
Qed.

(* TODO: commented out because of changes in definitions. Plus, it would be better 
to use more basic theorems to prove this one
Theorem fun_composition: forall (U V W: Type) (A: Ensemble U)  (B: Ensemble V) (C: Ensemble W) f g x,
(exists H_f: (In (partial_function A B) f /\ In (domain f) x), exists H_g:(In (partial_function B C) g /\ In (domain g) (app f x H_f)), True)
->
(exists H_f2: (In (partial_function A B) f /\ In (domain f) x), exists H_g:(In (partial_function B C) g /\ In (domain g) (app f x H_f2)),
 exists H_fg: (In (partial_function A C) (composition f g) /\ In (domain (composition f g)) x), 
app (composition f g) x H_fg = app g (app f x H_f2) H_g
).
intros.
elim H; intros; clear H.
elim H0; intros; clear H0.
exists x0.
exists x1.
cut (In (partial_function A C) (composition f g) /\ In (domain (composition f g)) x); intros.
exists H0.
unfold app at 1; apply (iota_ind W (codomain_unique_inhabitation U W A C (composition f g) x H0) (fun y0:W => (composition f g) (x,y0))).
intros.
elim H1; intros.
apply H3.
constructor.
exists (app f x x0); split; [unfold fst | unfold snd].
apply app_trivial_property.
apply app_trivial_property.
exists (app g (app f x x0) x1).
split.
constructor.
exists (app f x x0); unfold fst, snd; split.
apply app_trivial_property.
apply app_trivial_property.
intros.
inversion H1.
unfold app at 1; apply (iota_ind W (codomain_unique_inhabitation V W B C g (app f x x0) x1) (fun y : W => g (app f x x0, y))).
intros.
inversion H3.
inversion H5.
apply H8.
replace (app f x x0) with x2.
intuition.
apply identifying_app; intuition.
exists x'.
split.
inversion H3.
replace (app f x x0) with x2.
intuition.
apply identifying_app; intuition.
intros.
elim x1; intros.
inversion H6.
apply H9 with (app f x x0).
inversion H7.
inversion H11.
replace x' with x2; [ assumption | ].
apply H9 with (app f x x0).
assumption.


inversion H7; intuition.

induction H6.
apply H8 with (app f x x0).
inversion H7; inversion H9.
replace x' with x2; [ assumption | ].

intuition.

inversion H6.
inversion H7.

intuition.
apply identifying_app; assumption.
apply identifying_app; assumption.
split.
elim x0; elim x1; intros.
apply composition_is_partial with B; assumption.
apply composition_domain with A B.
assumption.
exists x0.
intuition.
Qed.
*)

Theorem fun002: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_bijection A B) (total_injection A B).
Proof.
firstorder.
Qed.


Theorem fun003: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_bijection A B) (total_surjection A B).
Proof.
firstorder.
Qed.

Theorem fun004: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 (total_bijection A B) = (Intersection (total_injection A B) (total_surjection A B)).
Proof.
intros.
apply Extensionality_Ensembles.
unfold Same_set; unfold Included.
split.
intros.
unfold total_injection; unfold total_surjection.
elim H; intros.
elim H0; intros.
unfold total_injection; unfold total_surjection.
intuition.
intros.
elim H; intros.
firstorder.
Qed.

Theorem fun005: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_injection A B) (total_function A B).
Proof.
firstorder.
Qed.

Theorem fun006: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_injection A B) (partial_injection A B).
Proof.
firstorder.
Qed.

Theorem fun007: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_surjection A B) (total_function A B).
Proof.
firstorder.
Qed.

Theorem fun008: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_surjection A B) (partial_surjection A B).
Proof.
firstorder.
Qed.

Theorem fun009: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (total_function A B) (partial_function A B).
Proof.
firstorder.
Qed.

Theorem fun010: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (partial_injection A B) (partial_function A B).
Proof.
firstorder.
Qed.

Theorem fun011: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included (partial_surjection A B) (partial_function A B).
Proof.
firstorder.
Qed.

Theorem fun012: forall (U V:Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)),
 In (partial_function A B) f -> In (relation A B) f.
Proof.
intros.
elim H.
firstorder.
Qed.

(*
claim fun013 /\A,B /\f:(partial.injective A B) (inv f) in (partial.injective B A).
claim fun014 /\A,B /\f:(total.surjective A B) (inv f) in (total.surjective B A).
claim fun015 /\A,B /\f:(total.injective A B) (inv f) in (total.injective B A).
claim fun016 /\A,B,C /\f:(partial.function A B) /\g:(partial.function B C) (partial.function A C) (f ; g).
claim fun017 /\A,B,C /\f:(partial.injective A B) /\g:(partial.injective B C) (partial.injective A C) (f ; g).
claim fun018 /\A,B,C /\f:(partial.surjective A B) /\g:(partial.surjective B C) (partial.surjective A C) (f ; g).
claim fun019 /\A,B,C /\f:(total.surjective A B) /\g:(total.function B C) (total.function A C) (f ; g).
claim fun020 /\A,B,C /\f:(total.bijective A B) /\g:(total.injective B C) (total.injective A C) (f ; g).
claim fun021 /\A,B,C /\f:(total.surjective A B) /\g:(total.surjective B C) (total.surjective A C) (f ; g).
claim fun022 /\A,B,C /\f:(total.bijective A B) /\g:(total.bijective B C) (total.bijective A C) (f ; g).
claim fun023 /\A (total.bijective A A) (id A).
claim fun024 /\A,B /\f,g:(partial.function A B) (partial.function A B) (f union g).
*)

(*
claim fun025 /\A,B,C /\f:(total.function A B) /\g:(total.function A C) ((f >< g) A = (B times C)).
claim fun026 /\A,B,C /\f:(total.function A B) /\g:(total.function A C) (prj1 ((f >< g) A) = B).
claim fun027 /\A,B,C /\f:(total.function A B) /\g:(total.function A C) (prj2 ((f >< g) A) = C).
claim fun028 /\A,B,C,D /\h:(total.function A B) /\k:(total.function C D) (((h || k) (A times C)) = (B times D)).
claim fun029 /\A,B,C,D /\h:(total.function A B) /\k:(total.function C D) (prj1 ((h || k) (A times C)) = B).
claim fun030 /\A,B,C,D /\h:(total.function A B) /\k:(total.function C D) (prj2 ((h || k) (A times C)) = D).
*)
