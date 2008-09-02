(* Library of definitions for set theory *)

Require Export Ensembles.

(* Note: when building an ensemble upon a type, you likely want to use the Full_set construct *)

(* in: see In *)

(* notin *)

Definition NotIn (U: Type) (A:Ensemble U) (x:U) := ~ (In U A x).

(* subseteq: see Included *)

(* subset: see Strict_Included *)

(* nsubseteq *)

Definition NotIncluded (U: Type) (A B:Ensemble U) := ~ (Included U A B).

(* nsubset *)

Definition NotStrict_Included (U: Type) (A B:Ensemble U) := ~ (Strict_Included U A B).

(* emptyset: see Empty_set *)

(* Set defined in comprehension *)

(* Here we see that sets here are exactly how they were defined in BPhoX: witnesses of a property. Hence a set defined in comprehension is the truth of this property wrt its argument.

Hence if in B we have: !x. x : { z | z : Z & z >= 10}, we will have in Coq:
forall (x:Z), In x (fun z:Z => (In (Ensemble Z) z  /\ z >= 10))
or something close.

Here is an example illustrating it:
Theorem truc: Included _ (fun x:nat => x >=1) (fun x:nat => x >=0).
unfold Included.
intros.
compute in H.
compute.
Require Omega.
omega.
Qed.
*)

Definition Comprehension (U:Type) (P:U->Prop):=P.

(* Another example:
Theorem test: In _ (Comprehension nat (fun x:nat => x=0)) 0.
compute.
Qed.
*)

(* singleton: see Singleton *)

(* union: see Union *)

(* inter: see Intersection *)

(* minus: see Setminus *)

(* Union: TODO *)

(* Inter: TODO *)


Require Export Powerset.
(* part: see Power_set *)

(* Example:
Theorem in_itself: In _ (Power_set nat (Full_set nat)) (Full_set nat).
compute.
constructor.
auto with sets.
Qed.
*)

(* part1 *)

Definition Power_set1 (U:Type) (A:Ensemble U) := Subtract (Ensemble U) (Power_set U A) (Empty_set U).

(* Example time:
Theorem easy: forall (U:Type) (A: Ensemble U), Included _ (Power_set1 U A) (Power_set U A).
intros.
unfold Included.
unfold Power_set1.
unfold Subtract.
compute.
intuition.
Qed.
*)

Require Export Infinite_sets.
(* finite *)

Definition Power_finite (U:Type) (A: Ensemble U) := Approximant U A.

(* Example time, again:
Theorem easyagain: forall (U: Type) (A: Ensemble U), Included _ (Power_finite U A) (Power_set U A).
intros.
unfold Included.
unfold Power_finite.
compute.
intros.
elim H; intros.
constructor.
tauto.
Qed.
*)

(* finite1 *)

Definition Power_finite1 (U:Type) (A: Ensemble U) := Subtract (Ensemble U) (Power_finite U A) (Empty_set U).
