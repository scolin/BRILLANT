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
Definition partial_function2 (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (rel U V A B) f 
  /\ forall (x: U) (y: V), In _ f (x,y) -> (forall (z: V), In _ f (x,z) -> y=z)).

Definition partial_injection (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (partial_function U V A B) f 
  /\ forall (x z: U) (y:V), In _ f (x,y) -> In _ f (z,y) -> x=z).

(* TODO: check if additional (In _ B y) hypotheses are needed. I think not, because
f's use of the A and B sets is set when stating it is a partial function/relation over those
sets *)
Definition partial_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (partial_function U V A B) f 
  /\ forall (y:V), exists x:U, In _ f (x,y)).

Definition partial_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_injection U V A B) f /\ In _ (partial_surjection U V A B) f).

Definition total_function (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) =>
  (  In _ (partial_function U V A B) f 
   /\ domain U V f = A).

Definition total_injection (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_injection U V A B) f /\ In _ (total_function U V A B) f).

Definition total_surjection (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => (In _ (partial_surjection U V A B) f /\ In _ (total_function U V A B) f).

Definition total_bijection (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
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

(* 
Definition RelationalChoice_on :=
  forall R:A->B->Prop,
    (forall x : A, exists y : B, R x y) ->
    (exists R' : A->B->Prop, subrelation R' R /\ forall x, exists! y, R' x y).
*)

(* Taken from ClassicalDefiniteDescription of Logic/ChoiceFacts *)
Definition Def (A: Type) := 
  forall P:A->Prop,
    A -> { x:A | (exists! x, P x) -> P x }.

(* TODO: still need to think this one thouroughly *)
(* SC: look into Init/Specif, with the definition of sig *)

Axiom app_rec:forall (U V:Type) (A: Ensemble U) (B: Ensemble V), 
  forall (P: Ensemble (U*V) -> U -> Type),
  (forall (f: Ensemble (U*V)) (x: U),  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> P f x) ->
  forall  (f: Ensemble (U*V)) (x: U), P f x.

Inductive app_spec (U V: Type) (A: Ensemble U) (B: Ensemble V): (Ensemble (U*V)) -> U -> V -> Prop :=
  app_intro: forall (f: Ensemble (U*V)) (x: U) (y: V), 
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> (f (x,y)) -> app_spec U V A B f x y.

Theorem app_ex: forall (U V:Type) (A: Ensemble U) (B: Ensemble V), 
  forall (f: Ensemble (U*V)) (x: U), {y: V | app_spec U V A B f x y}.
intros.
pattern f, x in |- *.
apply app_rec with U V A B.
intros.

cut (exists y:V, f0 (x0,y)).
intros.

cut (forall z:V, f0 (x0, z) -> {y : V | app_spec U V A B f0 x0 y}).
intros.
apply (ex_ind X).


generalize (ex_ind (forall z:V, f (x, z) -> {y:V | app_spec U V A B f0 x0 y}))


eapply ex_ind.

Check ex_ind.
cut (forall z:V, f0 (x0, z)).
intros.



cut ( (forall z:V, f0(x0,z)) -> {y : V | app_spec U V A B f0 x0 y}).
intros.
apply X.
intros.
elim H1.
intros.


apply (ex_ind V (fun z:V => f (x,z)) ({y:V | app_spec U V A B f0 x0 y})).

generalize (ex_ind).
intros.
generalize (H2 V (fun z:V => f(x,z)) (forall (z:V), In _ f (x,z) -> z = )).
intros.
(forall (z:V), In _ f (x,z) -> z = y)


elim H1.

induction H.
apply partial_function_ind with H.



Definition app (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U) :=
  proj1_sig (app_ex U V A B f x).

Check app.

Axiom images_rec: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U),
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> exists! y: V, f (x,y).

Axiom is_a_function: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (P: Ensemble (U*V) -> U -> Type),
  (forall (f: Ensemble (U*V)) (x: U), In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> P f x) -> 
  forall (f: Ensemble (U*V)) (x: U), P f x.

Inductive pfun_app (U V: Type) (A: Ensemble U) (B: Ensemble V):  (Ensemble (U*V)) -> U -> V -> Prop:= 
  pfun_app_intro: forall (f: Ensemble (U*V)) (x: U) (y: V),
   In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> (f (x,y)) -> pfun_app U V A B f x y.

Theorem image_of: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U), 
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> { y:V | pfun_app U V A B f x y}.
intros.
compute in H.
pattern f, x.
apply pfun_app_ind with U V A B.
elim H.

apply 

generalize (partial_function_ind U V A B).
intros.
compute in H.
compute in H0.
cut (V).
intros.
exists X.
constructor.
intuition.
intuition.

elimtype H0.
Check H0.
generalize (ex_ind); intros.
elim H0.

Check H0.
exists y.


Check partial_function_ind.


Theorem image_of: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U), 
  In _ (partial_function U V A B) f -> In _ (domain _ _ f) x -> { y:V | f (x,y)}.
intros.
pattern f,x in |- *.
apply (is_a_function U V A B).

Check images_rec.


Definition app (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)) (x: U) 
  (H: In (Ensemble (U * V)) (partial_function U V A B) f) :=
  proj1_sig (image_of U V A B f x H).

Print app.
Check app.

Theorem stuff: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)),
  In (Ensemble (U * V)) (partial_function U V A B) f -> forall (x:U), In _ (domain _ _ f) x -> exists! y:V, f (x,y).
intros.
induction H.
induction H0.
exists (x0).
unfold unique.
split; [ intuition | ].
intros.
apply H1 with x; intuition.
Qed.


(* 
def appP f x y = (f (x,y)).

def lInfix [4.95] f "app" x = Def \y (appP f x y).
*)
