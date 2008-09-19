(* Library about definitions for functions *)

Require Export Brelations.

(* TODO: try also for a "à la BBook" definition:
s +-> t == {r | r : s <-> t /\ (r~;r) <: id(t)}
*)

Inductive partial_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  partial_fun_intro : forall (f: Ensemble (U*V)),
    In (rel A B) f
  -> (forall (x: U) (y: V), In f (x,y) -> (forall (z: V), In f (x,z) -> y=z))
  -> partial_function U V A B f.
Implicit Arguments partial_function [U V].

(* This one is similar (the type seems different but deep down it is the same) *)
Definition partial_function2 (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (   In (rel A B) f
  /\ forall (x: U) (y: V), In f (x,y) -> (forall (z: V), In f (x,z) -> y=z)).
Implicit Arguments partial_function2 [U V].

Definition partial_injection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (   In (partial_function A B) f
  /\ forall (x z: U) (y:V), In f (x,y) -> In f (z,y) -> x=z).
Implicit Arguments partial_injection [U V].

(* TODO: check if additional (In B y) hypotheses are needed. I think not, because
f's use of the A and B sets is set when stating it is a partial function/relation over those
sets *)
Definition partial_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (   In (partial_function A B) f
  /\ forall (y:V), exists x:U, In f (x,y)).
Implicit Arguments partial_surjection [U V].

Definition partial_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_injection A B) f /\ In (partial_surjection A B) f).
Implicit Arguments partial_bijection [U V].

Definition total_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (  In (partial_function A B) f
   /\ domain f = A).
Implicit Arguments total_function [U V].

Definition total_injection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_injection A B) f /\ In (total_function A B) f).
Implicit Arguments total_injection [U V].

Definition total_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_surjection A B) f /\ In (total_function A B) f).
Implicit Arguments total_surjection [U V].

Definition total_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In (partial_bijection A B) f /\ In (total_function A B) f).
Implicit Arguments total_bijection [U V].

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
compute in H4.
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
  In (partial_function A B) f -> In (domain f) x ->
   inhabited V.
Proof.
intros.
apply Inhabitation with (fun y : V => f (x,y) /\ (forall z : V, f (x,z) -> z = y)).
apply non_empty_partial_function_is_uniquely_inhabited with A B; intuition.
Qed.

Definition codomain_unique_inhabitation2: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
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
  (is_partial_function: In (partial_function A B) f) (element_in_domain: In (domain f) x) :=
  iota V
     (codomain_unique_inhabitation U V A B f x is_partial_function element_in_domain)
     (fun y:V => f (x,y)).
Implicit Arguments app [U V A B].

Inductive app_property (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U) (P: V -> Prop): Prop :=
  app_intro:
  forall (is_partial_function: In (partial_function A B) f) (element_in_domain: In (domain f) x),
   (P (@app U V A B f x is_partial_function element_in_domain)) -> 
   app_property U V A B f x P.

Inductive applicable (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U): Prop :=
  applicable_i: In (partial_function A B) f -> In (domain f) x ->
  applicable U V A B f x.
Implicit Arguments applicable [U V].

Fixpoint plop1 (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U) (plop: applicable A B f x) :=
match plop with
| applicable_i partiality domainity => partiality
end.

Fixpoint plop2 (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U) (plop: applicable A B f x) :=
match plop with
| applicable_i partiality domainity => domainity
end.

Definition app2 (U V:Type) (A: Ensemble U) (B: Ensemble V)(f: Ensemble (U*V)) (x:U)
  (is_app: applicable A B f x) :=
  iota V
     (codomain_unique_inhabitation U V A B f x (plop1 U V A B f x is_app) (plop2 U V A B f x is_app))
     (fun y:V => f (x,y)).
Implicit Arguments app2 [U V A B].

Theorem testing_app2: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x:U),
(exists H:(applicable A B f x), True) -> exists y, (exists H1: (applicable A B f x), app2 f x H1 = y).
intros.
elim H; intros.
exists (app2 f x x0).
exists x0.
intuition.
Qed.

(* Conclusion: the handiest "app" definition seems to be app2. It requires "only" wrapping
the statement containing the app into an "exists" construct. The only problem would be
finding A and B. Maybe I will have to replace the partiality of f by a simple statement about its 
functionality. *)

Theorem identifying_app: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x:U)
  (H: In (partial_function A B) f)
  (H1: In (domain f) x),
  forall (y:V), In f (x,y) -> y = (app f x H H1).
Proof.
intros.
unfold app.
apply (iota_ind V (codomain_unique_inhabitation U V A B f x H H1) (fun y0:V => f(x,y0))).
intros.
induction H.
apply H3 with x.
intuition.
firstorder.
induction H.
exists y.
split.
intuition.
firstorder.
Qed.

Theorem fun001: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (f: Ensemble (U*V))
  (H: In (partial_function A B) f) (x: U) (H1:  In (domain f) x),
  exists! y, In B y /\ y = (app f x H H1).
Proof.
intros.
exists (app f x H H1).
split.
 split; [ | reflexivity ].
 unfold app.
 apply (iota_ind V (codomain_unique_inhabitation U V A B f x H H1) (fun y0:V => f (x,y0))).
 induction H.
 induction H.
 compute in H.
 intros.
 induction H2.
 generalize (H (x,b) H2).
 intros.
 inversion H4; intuition.
 induction H.
 induction H.
 compute in H.
 induction H1.
 exists x0.
 apply unique_image with A B.
 constructor.
 constructor.
 exact H.
 exact H0.
 compute.
 exists x0; assumption.
 intuition.
 firstorder.
Qed.

(* Library about theorems for functions *)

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
 In (partial_function A B) f -> In (rel A B) f.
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
