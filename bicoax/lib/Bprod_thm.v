(* Library of theorems about products *)

Require Export Bprod_def.

Theorem prod002: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (x: U) (y: V),  In U A x -> In V B y -> In (prod U V) (times U V A B) (x,y).
Proof.
intros.
constructor; assumption.
Qed.

Theorem prod003: forall (U V: Type) (X: Prop) (A: Ensemble U) (B: Ensemble V) (z: prod U V),
  (forall (x: U) (y: V), In _ A x -> In _ B y -> z = (x,y) -> X) -> In _ (times U V A B) z -> X.
Proof.
intros.
induction H0.
apply H with a b; intuition.
Qed.

Theorem prod004: forall (U V: Type) (X: Prop) (x x': U) (y y': V), ((x = x' -> y = y' -> X) -> (x,y) = (x',y') -> X).
Proof.
intros.
apply H; injection H0; intuition.
Qed.

Theorem prod005: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In _ (times U V A B) z -> (exists x:U, fst z = x).
Proof.
intros.
induction H.
exists a; intuition.
Qed.

Theorem prod006: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In _ (times U V A B) z -> (exists y: V, snd z = y).
Proof.
intros.
induction H.
exists b; intuition.
Qed.

Theorem prod007: forall (U V: Type) (x: U) (y: V), fst (x,y) = x.
Proof.
intuition.
Qed.

Theorem prod008: forall (U V: Type) (x: U) (y: V), snd (x,y) = y.
Proof.
intuition.
Qed.

Theorem prod009: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In _ (times U V A B) z -> In _ A (fst z).
Proof.
intros.
induction H.
intuition.
Qed.

(* SC: An alternative to show that bicoax definitions of sets are really close to that of bphox *)
Theorem prod009_2: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In _ (times U V A B) z -> A (fst z).
Proof.
intros.
induction H.
intuition.
Qed.

Theorem prod010: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (z: U * V), In _ (times U V A B) z -> In _ B (snd z).
Proof.
intros.
induction H.
intuition.
Qed.

Theorem prod011: forall (U V: Type) (A: Ensemble U) (B: Ensemble V) (x: U * V), In _ (times U V A B) x -> (fst x, snd x)=x.
Proof.
intros.
induction H.
intuition.
Qed.

(* times + subseteq *)

Theorem times002: forall (U V: Type) (A C: Ensemble U) (B D: Ensemble V), Included _ A C -> Included _ B D -> Included _ (times U V A B) (times U V C D).
Proof.
unfold Included.
intros.
induction H1.
constructor; intuition.
Qed.

(* prj1 *)

(* untested
SC: not the correct type, thus should'nt work
theorem prj1001 /\A,B (prj1 A times B = A).
*)

(* prj2 *)

(* untested
SC: see remark for prj1001
theorem prj2001 /\A,B (prj2 A times B = B).
*)
