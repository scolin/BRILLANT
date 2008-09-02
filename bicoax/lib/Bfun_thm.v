(* Library about theorems for functions *)

Require Export Bfun_def.

Theorem fun001: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (f: Ensemble (U*V))
  (H: In (Ensemble (U * V)) (partial_function U V A B) f) (x: U) (H1:  In _ (domain _ _ f) x),
  exists! y, In _ B y /\ y = (app U V A B f x H H1).
Proof.
intros.
exists (app U V A B f x H H1).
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

Theorem fun002: forall (U V:Type) (A: Ensemble U) (B: Ensemble V), 
 Included _ (total_bijection U V A B) (total_injection U V A B).
Proof.
firstorder.
Qed.

Theorem fun003: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (total_bijection U V A B) (total_surjection U V A B).
Proof.
firstorder.
Qed.

Theorem fun004: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 (total_bijection U V A B) = (Intersection _ (total_injection U V A B) (total_surjection U V A B)).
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
 Included _ (total_injection U V A B) (total_function U V A B).
Proof.
firstorder.
Qed.

Theorem fun006: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (total_injection U V A B) (partial_injection U V A B).
Proof.
firstorder.
Qed.

Theorem fun007: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (total_surjection U V A B) (total_function U V A B).
Proof.
firstorder.
Qed.

Theorem fun008: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (total_surjection U V A B) (partial_surjection U V A B).
Proof.
firstorder.
Qed.

Theorem fun009: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (total_function U V A B) (partial_function U V A B).
Proof.
firstorder.
Qed.

Theorem fun010: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (partial_injection U V A B) (partial_function U V A B).
Proof.
firstorder.
Qed.

Theorem fun011: forall (U V:Type) (A: Ensemble U) (B: Ensemble V),
 Included _ (partial_surjection U V A B) (partial_function U V A B).
Proof.
firstorder.
Qed.

Theorem fun012: forall (U V:Type) (A: Ensemble U) (B: Ensemble V) (f: Ensemble (U*V)),
 In _ (partial_function U V A B) f -> In _ (rel U V A B) f.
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
