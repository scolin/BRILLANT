(* Library about definitions for functions *)

Require Export Brel_thm.

(* TODO: try also for a "à la BBook" definition:
s +-> t == {r | r : s <-> t /\ (r~;r) <: id(t)}
*)

Inductive partial_function (U V: Type) (A: Ensemble U) (B: Ensemble V): Ensemble (Ensemble (U*V)) :=
  partial_fun_intro : forall (f: Ensemble (U*V)),
    In _ (rel U V A B) f 
  -> (forall (x: U) (y z:V), In _ f (x,y) -> In _ f (x,z) -> y=z)
  -> partial_function U V A B f.

(* This one is similar (the type seems different but deep down it is the same) *)
Definition partial_function2 (U V: Type) (A: Ensemble U) (B: Ensemble V) :=
  fun f:(Ensemble (U*V)) => 
  (   In _ (rel U V A B) f 
  /\ forall (x: U) (y z:V), In _ f (x,y) -> In _ f (x,z) -> y=z).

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
Definition appP (U V: Type) := 
  fun f:(U*V) -> Prop => fun x : U => fun y : V => f (x,y).

Definition app (U V:Type) :=
  fun f:(U*V)->Prop => fun x:U => Def V.
Check app.

Def  V (fun y => f (x,y)).

(* 
def appP f x y = (f (x,y)).

def lInfix [4.95] f "app" x = Def \y (appP f x y).
*)