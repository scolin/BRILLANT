(* Library about theorems for functions *)

Require Export Bfun_def.

Theorem fun001: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (f: Ensemble (U*V))
  (H: In (Ensemble (U * V)) (partial_function U V A B) f) (x: U) (H1:  In _ (domain _ _ f) x),
  exists! y, In _ B y /\ y = (app U V A B f x H H1).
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
 
 induction H4.
 dependent inversion_clear H with (x,b).

(*
Theorem fun001: forall (U V: Type) (A: Ensemble U) (B:Ensemble V) (f: Ensemble (U*V))
  (H: In (Ensemble (U * V)) (partial_function U V A B) f) (x: U) (H1:  In _ (domain _ _ f) x),
  exists! y, In _ B y /\ y = (app U V A B f x H H1).
intros.
exists (app U V A B f x H H1).
split.
 split; [ | reflexivity ].
 unfold app.
 apply (iota_ind V (codomain_unique_inhabitation U V A B f x H H1) (fun y0:V => f (x,y0))).
 intros.
 induction H.
 induction H.
 compute in H.
*) 

(*
claim fun001 /\A,B /\f:(partial.function A B) /\x:A \/!y:B (appP f x y).
claim fun002 /\A,B ((total.bijective A B) subseteq (total.injective A B)).
claim fun003 /\A,B ((total.bijective A B) subseteq (total.surjective A B)).
claim fun004 /\A,B ((total.bijective A B) = ((total.injective A B) inter (total.surjective A B))).
claim fun005 /\A,B ((total.injective A B) subseteq (total.function A B)).
claim fun006 /\A,B ((total.injective A B) subseteq (partial.injective A B)).
claim fun007 /\A,B ((total.surjective A B) subseteq (total.function A B)).
claim fun008 /\A,B ((total.surjective A B) subseteq (partial.surjective A B)).
claim fun009 /\A,B ((total.function A B) subseteq (partial.function A B)).
claim fun010 /\A,B ((partial.injective A B) subseteq (partial.function A B)).
claim fun011 /\A,B ((partial.surjective A B) subseteq (partial.function A B)).
claim fun012 /\A,B /\f:(partial.function A B) (relation A B) f.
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
