(* Library about definitions for functions *)

Require Export Brel_thm.

(* TODO: try also for a "à la BBook" definition:
s +-> t == {r | r : s <-> t /\ (r~;r) <: id(t)}
*)

Inductive partial_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  partial_fun_intro : forall (f: Ensemble (U*V)),
    In _ (rel U V A B) f 
  -> (forall (x: U) (y: V), In _ f (x,y) -> (forall (z: V), In _ f (x,z) -> y=z))
  -> partial_function U V A B f.

(* This one is similar (the type seems different but deep down it is the same) *)
Definition partial_function2 (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (rel U V A B) f 
  /\ forall (x: U) (y: V), In _ f (x,y) -> (forall (z: V), In _ f (x,z) -> y=z)).

Definition partial_injection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (partial_function U V A B) f 
  /\ forall (x z: U) (y:V), In _ f (x,y) -> In _ f (z,y) -> x=z).

(* TODO: check if additional (In _ B y) hypotheses are needed. I think not, because
f's use of the A and B sets is set when stating it is a partial function/relation over those
sets *)
Definition partial_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (partial_function U V A B) f 
  /\ forall (y:V), exists x:U, In _ f (x,y)).

Definition partial_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_injection U V A B) f /\ In _ (partial_surjection U V A B) f).

Definition total_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) =>
  (  In _ (partial_function U V A B) f 
   /\ domain U V f = A).

Definition total_injection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_injection U V A B) f /\ In _ (total_function U V A B) f).

Definition total_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_surjection U V A B) f /\ In _ (total_function U V A B) f).

Definition total_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_bijection U V A B) f /\ In _ (total_function U V A B) f).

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

(* Inhabited V (fun x : V => In V B x /\ (forall y : V, In V B y -> x = y)) *)

Theorem non_empty_partial_function_is_uniquely_inhabited: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
  forall (f: Ensemble (U*V)) (x: U), 
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x ->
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
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> forall (y:V), In _ f (x,y) -> unique (fun y => f (x,y)) y.
Proof.
intros.
split.
intuition.
induction H.
intros; apply H2 with x; intuition.
Qed.

Definition codomain_unique_inhabitation: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
  forall (f: Ensemble (U*V)) (x: U), 
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x ->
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
  (is_partial_function: In _ (partial_function U V A B) f) (element_in_domain: In _ (domain _ _ f) x) :=
  iota V
     (codomain_unique_inhabitation U V A B f x is_partial_function element_in_domain)
     (fun y:V => f (x,y)).

Theorem identifying_app: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x:U)
  (H: In (Ensemble (U * V)) (partial_function U V A B) f)
  (H1:  In _ (domain _ _ f) x),
  forall (y:V), In _ f (x,y) -> y = (app U V A B f x H H1).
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
