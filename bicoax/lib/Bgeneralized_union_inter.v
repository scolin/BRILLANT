
Require Export Bfunctions.

(* Generalized Intersection *)

Inductive GenIntersection (U:Type) (u: Ensemble (Ensemble U)): Ensemble U :=
  GenIntersection_intro: forall (x:U), (forall (y:Ensemble U), In u y -> In y x) -> GenIntersection U u x.
Implicit Arguments GenIntersection [U].
Notation "'inter' u" := (GenIntersection u) (at level 6, no associativity): eB_scope.

(* Quantified Intersection *)

Inductive QuantifiedIntersection (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)): Ensemble T :=
  QuantifiedIntersection_intro: forall (y: T),  (forall (x:S), In s x -> In (f x) y) -> QuantifiedIntersection S T s f y.
Implicit Arguments QuantifiedIntersection [S T].
Notation "⋂ x · ( K | E )" := (QuantifiedIntersection (fun x => K) (fun x => E)) (at level 200, no associativity): eB_scope.

(* Generalized Union *)

Inductive GenUnion (U:Type) (u: Ensemble (Ensemble U)): Ensemble U :=
  GenUnion_intro: forall (x: U), (exists y, In u y /\ In y x) -> GenUnion U u x.
Implicit Arguments GenUnion [U].
Notation "'union' u" := (GenUnion u) (at level 6, no associativity): eB_scope.

(* Quantified Union *)
Inductive QuantifiedUnion (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)): Ensemble T :=
  QuantifiedUnion_intro: forall (y: T),  (exists x, In s x /\ In (f x) y) -> QuantifiedUnion S T s f y.
Implicit Arguments QuantifiedUnion [S T].
Notation "⋃ x · ( K | E )" := (QuantifiedIntersection (fun x => K) (fun x => E)) (at level 200, no associativity): eB_scope.

(* Validity of generalized intersection and union *)

(* TODO: move this theorem somewhere in chapter 2 *)

Theorem not_in_emptyset_singleton_inhabited: forall (U: Type) (X: Ensemble U), ~ (In (Singleton (Empty_set U)) X) -> Inhabited U X.
Proof.
intros.
cut (X <> (Empty_set _)).
intros.
generalize (not_empty_Inhabited _ X H0); intros H1.
assumption.
intros H0; apply H.
intuition.
Qed.

Theorem valid_GenIntersection: forall (U: Type) (s: Ensemble U) (u: Ensemble (Ensemble U)),
In (Power_set1 (Power_set s)) u ->
GenIntersection u = (Comprehension (fun x => In s x /\ (forall (y:Ensemble U), In u y -> In y x))).
Proof.
intros U s u H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
constructor; [ | intuition ].
repeat (induction H).
generalize (not_in_emptyset_singleton_inhabited (Ensemble U) X H1).
intros.
induction H2.
cut (Included x0 s); intros y.
intuition.
intros.
generalize (H x0 H2); intros.
induction H4.
apply H4; intuition.
induction H0.
constructor.
intuition.
Qed.

(* TODO: check that these hypotheses match the BBook *)
Theorem valid_QuantifiedIntersection: forall (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)) (t: Ensemble T),
(forall (x: S), In s x -> Included (f x) t) -> (exists x, In s x) ->
QuantifiedIntersection s f = (Comprehension (fun y => In t y /\ (forall (x:S), In s x -> In (f x) y))).
Proof.
intros S T s f t H H0.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H1.
induction H1.
constructor; [ | intuition ].
induction H0.
generalize (H x H0); intros H2.
generalize (H1 x H0); intros H3.
generalize (H2 y H3); intuition.
induction H1.
constructor.
intuition.
Qed.

Theorem valid_GenUnion: forall (U: Type) (s: Ensemble U) (u: Ensemble (Ensemble U)),
In (Power_set (Power_set s)) u ->
GenUnion u = (Comprehension (fun x => In s x /\ (exists y:(Ensemble U), In u y /\ In y x))).
Proof.
intros U s u H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
induction H0.
repeat (induction H).
constructor.
generalize (H x0 (proj1 H0)); intros.
repeat (induction H1).
apply H1; intuition.
exists x0; intuition.
induction H0.
constructor.
intuition.
Qed.

Theorem valid_QuantifiedUnion: forall (S T: Type) (s: Ensemble S) (f: S -> (Ensemble T)) (t: Ensemble T),
(forall (x: S), In s x -> Included (f x) t) ->
QuantifiedUnion s f = (Comprehension (fun y => In t y /\ (exists x:S, In s x /\ In (f x) y))).
Proof.
intros S T s f t H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
constructor.
induction H0.
generalize (H x (proj1 H0)); intuition.
intuition.
induction H0.
constructor.
intuition.
Qed.

(* The theorems of the section *)

Theorem  GenIntersection_QuantifiedIntersection: forall (U: Type) (u: Ensemble (Ensemble U)), GenIntersection u = QuantifiedIntersection u (fun y => y).
Proof.
intros U u.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
constructor.
intros x0 H0.
induction H.
apply (H x0 H0).
induction H.
constructor.
intros y0 H0.
apply H; intuition.
Qed.

Theorem QuantifiedIntersection_GenIntersection: forall (S T: Type) (s:Ensemble S) (f: S -> Ensemble T), QuantifiedIntersection s f = GenIntersection (range (lambda  s f)).
Proof.
intros S T s f.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
constructor.
intros x0 H0.
induction H.
induction H0.
elim H0; intros x0 H1.
inversion H1.
rewrite H5; apply H; intuition.
induction H.
constructor.
intros x0 H0.
apply H.
constructor.
exists x0.
constructor; intuition.
Qed.

Theorem GenUnion_QuantifiedUnion: forall (U: Type) (u: Ensemble (Ensemble U)), GenUnion u = QuantifiedUnion u (fun y => y).
Proof.
intros U u.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
constructor.
induction H.
induction H.
exists x0; intuition.
induction H.
induction H.
constructor.
exists x; intuition.
Qed.

Theorem QuantifiedUnion_GenUnion: forall (S T: Type) (s: Ensemble S) (f: S -> Ensemble T), QuantifiedUnion s f = GenUnion (range (lambda  s f)).
Proof.
intros S T s f.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
constructor.
induction H.
induction H.
exists (f x).
split; [ constructor; exists x; constructor; intuition | intuition ].
induction H.
induction H.
elim H; intros H0 H1.
induction H0.
induction H0.
constructor.
exists x0.
inversion H0.
split; [ intuition | rewrite <- H5; intuition].
Qed.

Theorem QuantifiedIntersection_QuantifiedUnion_assoc: forall (S T U: Type) (s: Ensemble S) (E: S -> Ensemble T) (F: T -> Ensemble U),
 (QuantifiedIntersection (QuantifiedUnion s E) F) =
 (QuantifiedIntersection s (fun x => (QuantifiedIntersection (E x) F))).
Proof.
intros S T U s E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
constructor; intros x H0.
constructor.
intros x0 H1.
apply H.
constructor.
exists x; intuition.
induction H.
constructor.
intros x H0.
induction H0.
induction H0.
generalize (H x (proj1 H0)).
intros H1.
induction H1.
apply H1; intuition.
Qed.

Theorem QuantifiedUnion_QuantifiedUnion_assoc: forall (S T U: Type) (s: Ensemble S) (E: S -> Ensemble T) (F: T -> Ensemble U),
 (QuantifiedUnion (QuantifiedUnion s E) F) =
 (QuantifiedUnion s (fun x => (QuantifiedUnion (E x) F))).
Proof.
intros S T U s E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
elim H; intros H0 H1.
induction H0.
induction H0.
constructor.
exists x.
split; [ intuition | constructor; exists y0; intuition].
induction H.
induction H.
elim H; intros H0 H1; induction H1.
induction H1.
constructor.
exists x0.
split; [ constructor; exists x; intuition | intuition ].
Qed.

Theorem GenIntersection_QuantifiedUnion_assoc: forall (S T: Type) (s: Ensemble S) (E: S -> Ensemble (Ensemble T)),
  (GenIntersection (QuantifiedUnion s E)) = QuantifiedIntersection s (fun x => GenIntersection (E x)).
Proof.
intros S T s E.
rewrite GenIntersection_QuantifiedIntersection.
rewrite QuantifiedIntersection_QuantifiedUnion_assoc.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
constructor.
intros.
rewrite GenIntersection_QuantifiedIntersection.
apply H; intuition.
induction H0.
constructor.
intros.
rewrite <- GenIntersection_QuantifiedIntersection.
apply H; intuition.
Qed.

Theorem GenUnion_QuantifiedUnion_assoc: forall (S T: Type) (s: Ensemble S) (E: S -> Ensemble (Ensemble T)),
  (GenUnion (QuantifiedUnion s E)) = QuantifiedUnion s (fun x => GenUnion (E x)).
Proof.
intros S T s E.
rewrite GenUnion_QuantifiedUnion.
rewrite QuantifiedUnion_QuantifiedUnion_assoc.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
constructor.
induction H.
exists x.
split; [ intuition | ].
rewrite GenUnion_QuantifiedUnion.
apply (proj2 H); intuition.
induction H0.
constructor.
induction H.
exists x.
split; [ intuition | ].
rewrite <- GenUnion_QuantifiedUnion.
intuition.
Qed.

(* SC: this proof is oddly long and uses a lot of demorgan laws. It would be interesting to look into this *)
Theorem QuantifiedIntersection_Union_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  Union (QuantifiedIntersection s E) (QuantifiedIntersection t F) =
  QuantifiedIntersection (times s t) (fun c => match c with | (x,y) => Union (E x) (F y) end).
Proof.
intros S T U s t E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; induction H; constructor; intros.
induction H0.
left; apply H; intuition.
induction H0.
right; apply H; intuition.
induction H.
cut (forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y \/ In (let (_,x1):=x in F x1) y).
intros.
cut ( (forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y)
     \/ (forall x, In (times s t) x -> In (let (_,x1):=x in F x1) y)).
intros.
cut ( (forall x0, In s x0 -> In (E x0) y)
     \/ (forall x1, In t x1 -> In (F x1) y)).
intros.
induction H2.
left; compute; constructor; exact H2.
right; compute; constructor; exact H2.
apply NNPP.
intros H2.
cut (~~
( (forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y)
  \/ (forall x, In (times s t) x -> In (let (_,x1):=x in F x1) y))).
intros H3.
apply H3.
apply and_not_or.
cut ((exists x0, In s x0 /\ ~(In (E x0) y)) /\ (exists x1, In t x1 /\ ~(In (F x1) y))).
intros.
induction H4.
induction H4; induction H5.
split.
apply ex_not_not_all.
induction H4; induction H5.
exists (x,x0).
intros H8.
apply H6; apply H8; constructor; intuition.
apply ex_not_not_all.
induction H4; induction H5.
exists (x,x0).
intros H8.
apply H7; apply H8; constructor; intuition.
cut ( ~((forall x0, In s x0 -> In (E x0) y)) /\ ~(forall x1, In t x1 -> In (F x1) y) ).
intros.
elim H4; split.
apply not_all_not_ex.
intros H7; apply H5.
intros.
generalize (H7 x0).
intros.
apply or_to_imply with (In s x0).
cut (~(In s x0) \/ ~~(In (E x0) y)).
intros.
elim H10; [ left; intuition | right; apply NNPP; intuition ].
apply not_and_or.
intuition.
intuition.
apply not_all_not_ex.
intros H7; apply H6.
intros.
generalize (H7 x1).
intros.
apply or_to_imply with (In t x1).
cut (~(In t x1) \/ ~~(In (F x1) y)).
intros.
elim H10; [ left; intuition | right; apply NNPP; intuition ].
apply not_and_or.
intuition.
intuition.
apply not_or_and.
intuition.
intuition.
apply NNPP.
intros H1.
cut (~~(
forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y \/ In (let (_,x1):=x in F x1) y
)).
intros H2; apply H2.
clear H2.
apply ex_not_not_all.
cut 
( (exists x, In (times s t) x /\ ~(In (let (x0, _):=x in E x0) y))
     /\ (exists x, In (times s t) x /\ ~(In (let (_,x1):=x in F x1) y))).
intros H2.
induction H2.
induction H2; induction H3.
exists (fst x, snd x0).
apply (proj2 (de_Morgan_not_implies_and (In (times s t) (fst x, snd x0)) (In (E (fst x)) y \/ In (F (snd x0)) y))).
split.
constructor.
induction H2; induction H2.
intuition.
induction H3; induction H3.
intuition.
apply and_not_or.
induction H2; induction H3.
split.
induction H2; intuition.
induction H3; intuition.
cut 
( ~~(exists x, In (times s t) x /\ ~(In (let (x0, _):=x in E x0) y))
     /\ ~~(exists x, In (times s t) x /\ ~(In (let (_,x1):=x in F x1) y))).
intros H2.
elim H2; split; apply NNPP; intuition.
apply not_or_and.
intros H2.
apply H1.
cut
( (forall x, ~(In (times s t) x /\ ~(In (let (x0, _):=x in E x0) y)))
     \/ (forall x, ~(In (times s t) x /\ ~(In (let (_,x1):=x in F x1) y)))).
intros.
induction H3.
left.
intros.
apply or_to_imply with (In (times s t) x).
cut (~(In (times s t) x) \/ ~~(In (let (x0, _):=x in E x0) y)).
intros.
induction H5; [left; intuition | right; apply NNPP; intuition].
apply not_and_or.
intros H5.
generalize (H3 x H5); intuition.
intuition.
right.
intros.
apply or_to_imply with (In (times s t) x).
cut (~(In (times s t) x) \/ ~~(In (let (_, x1):=x in F x1) y)).
intros.
induction H5; [left; intuition | right; apply NNPP; intuition].
apply not_and_or.
intros H5.
generalize (H3 x H5); intuition.
intuition.
induction H2.
left.
apply not_ex_all_not.
intuition.
right.
apply not_ex_all_not.
intuition.
intuition.
intros.
generalize (H x H0); intros.
induction H0; induction H1; intuition.
Qed.


Theorem QuantifiedUnion_Intersection_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  Intersection (QuantifiedUnion s E) (QuantifiedUnion t F) =
  QuantifiedUnion (times s t) (fun c => match c with | (x,y) => Intersection (E x) (F y) end).
Proof.
intros S T U s t E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H; induction H.
induction H0; induction H0.
constructor.
exists (x, x0).
split; [ constructor; intuition | constructor; intuition ].
induction H.
induction H.
induction H.
induction H.
induction H0.
split.
constructor; exists a; intuition.
constructor; exists b; intuition.
Qed.


Theorem QuantifiedIntersection_times_distr: forall (S T U V: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble V),
  times (QuantifiedIntersection s E) (QuantifiedIntersection t F) =
  QuantifiedIntersection (times s t) (fun c => match c with | (x,y) => times (E x) (F y) end).
Proof.
intros S T U V s t E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
induction H0.
constructor.
intros.
induction H1.
constructor; [ apply H; intuition | apply H0; intuition ].
*)


cut (forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y /\ In (let (_,x1):=x in F x1) y).
intros.
cut ( (forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y)
     /\ (forall x, In (times s t) x -> In (let (_,x1):=x in F x1) y)).
intros.
cut ( (forall x0, In s x0 -> In (E x0) y)
     /\ (forall x1, In t x1 -> In (F x1) y)).
intros.
induction H2.
left; compute; constructor; exact H2.
right; compute; constructor; exact H2.
apply NNPP.
intros H2.
cut (~~
( (forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y)
  \/ (forall x, In (times s t) x -> In (let (_,x1):=x in F x1) y))).
intros H3.
apply H3.
apply and_not_or.
cut ((exists x0, In s x0 /\ ~(In (E x0) y)) /\ (exists x1, In t x1 /\ ~(In (F x1) y))).
intros.
induction H4.
induction H4; induction H5.
split.
apply ex_not_not_all.
induction H4; induction H5.
exists (x,x0).
intros H8.
apply H6; apply H8; constructor; intuition.
apply ex_not_not_all.
induction H4; induction H5.
exists (x,x0).
intros H8.
apply H7; apply H8; constructor; intuition.
cut ( ~((forall x0, In s x0 -> In (E x0) y)) /\ ~(forall x1, In t x1 -> In (F x1) y) ).
intros.
elim H4; split.
apply not_all_not_ex.
intros H7; apply H5.
intros.
generalize (H7 x0).
intros.
apply or_to_imply with (In s x0).
cut (~(In s x0) \/ ~~(In (E x0) y)).
intros.
elim H10; [ left; intuition | right; apply NNPP; intuition ].
apply not_and_or.
intuition.
intuition.
apply not_all_not_ex.
intros H7; apply H6.
intros.
generalize (H7 x1).
intros.
apply or_to_imply with (In t x1).
cut (~(In t x1) \/ ~~(In (F x1) y)).
intros.
elim H10; [ left; intuition | right; apply NNPP; intuition ].
apply not_and_or.
intuition.
intuition.
apply not_or_and.
intuition.
intuition.
apply NNPP.
intros H1.
cut (~~(
forall x, In (times s t) x -> In (let (x0, _):=x in E x0) y \/ In (let (_,x1):=x in F x1) y
)).
intros H2; apply H2.
clear H2.
apply ex_not_not_all.
cut 
( (exists x, In (times s t) x /\ ~(In (let (x0, _):=x in E x0) y))
     /\ (exists x, In (times s t) x /\ ~(In (let (_,x1):=x in F x1) y))).
intros H2.
induction H2.
induction H2; induction H3.
exists (fst x, snd x0).
apply (proj2 (de_Morgan_not_implies_and (In (times s t) (fst x, snd x0)) (In (E (fst x)) y \/ In (F (snd x0)) y))).
split.
constructor.
induction H2; induction H2.
intuition.
induction H3; induction H3.
intuition.
apply and_not_or.
induction H2; induction H3.
split.
induction H2; intuition.
induction H3; intuition.
cut 
( ~~(exists x, In (times s t) x /\ ~(In (let (x0, _):=x in E x0) y))
     /\ ~~(exists x, In (times s t) x /\ ~(In (let (_,x1):=x in F x1) y))).
intros H2.
elim H2; split; apply NNPP; intuition.
apply not_or_and.
intros H2.
apply H1.
cut
( (forall x, ~(In (times s t) x /\ ~(In (let (x0, _):=x in E x0) y)))
     \/ (forall x, ~(In (times s t) x /\ ~(In (let (_,x1):=x in F x1) y)))).
intros.
induction H3.
left.
intros.
apply or_to_imply with (In (times s t) x).
cut (~(In (times s t) x) \/ ~~(In (let (x0, _):=x in E x0) y)).
intros.
induction H5; [left; intuition | right; apply NNPP; intuition].
apply not_and_or.
intros H5.
generalize (H3 x H5); intuition.
intuition.
right.
intros.
apply or_to_imply with (In (times s t) x).
cut (~(In (times s t) x) \/ ~~(In (let (_, x1):=x in F x1) y)).
intros.
induction H5; [left; intuition | right; apply NNPP; intuition].
apply not_and_or.
intros H5.
generalize (H3 x H5); intuition.
intuition.
induction H2.
left.
apply not_ex_all_not.
intuition.
right.
apply not_ex_all_not.
intuition.
intuition.
intros.
generalize (H x H0); intros.
induction H0; induction H1; intuition.




intros S T U s t E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
induction H0.
constructor.
intros.
induction H1.
constructor; [ apply H; intuition | apply H0; intuition ].
induction H.
induction y.
assert (forall x, In (times s t) x -> (In (E (fst x)) a /\ In (F (snd x)) b)).
intros.
generalize (H x H0); intros.
induction H0.
inversion H1.
compute in H1 |- *; intuition.
assert (forall x, (In (times s t) x -> (In (E (fst x)) a)) /\ (In (times s t) x -> (In (F (snd x)) b))).
split; intros H1; generalize (H0 x H1); intuition.
generalize (proj1 (forall_associativity (S*T) (fun x => (In (times s t) x -> (In (E (fst x)) a))) (fun x => (In (times s t) x -> (In (F (snd x)) b)))) H1).
intros.
assert ((forall x0, In s x0 -> In (E x0) a) /\ (forall x1, In t x1 -> In (F x1) b)).
induction H2.
assert (forall x0 x1, (In s x0 -> In (E x0) a) /\ (In t x1 -> In (F x1) b)).
intros.
assert ((In (times s t) (x0,x1)) \/ ~ (In (times s t) (x0,x1))).
apply classic.
induction H4.
generalize (H2 (x0,x1) H4); intros.
generalize (H3 (x0,x1) H4); intros.
compute in * |- *; intuition.
assert (~(In s x0) \/ ~(In t x1)).
apply not_and_or.
intros H5; apply H4.
constructor; intuition.
induction H5.
split; [ intros; contradiction | ].


apply NNPP.
intros H5.
apply H4.
generalize (not_and_or (In s x0 -> In (E x0) a) (In t x1 -> In (F x1) b) H5).
intros.

constructor.
induction H6.



assert ((In s x0 /\ In t x1) -> (In (E x0) a /\ In (F x1) b)).
intros.
induction H4.
assert (In (times s t) (x0,x1)).
constructor; intuition.
generalize (H2 (x0,x1) H6); intros.
generalize (H3 (x0,x1) H6); intros.
intuition.


induction H2.


induction x; intros.

inversion H1.
compute.
intuition.
inversion H1; compute; intuition.




Theorem QuantifiedUnion_times_distr: forall (S T U: Type) (s: Ensemble S) (t: Ensemble T) (E: S -> Ensemble U) (F: T -> Ensemble U),
  times (QuantifiedUnion s E) (QuantifiedUnion t F) =
  QuantifiedUnion (times s t) (fun c => match c with | (x,y) => times (E x) (F y) end).
Proof.
intros S T U s t E F.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H; induction H.
induction H0; induction H0.
constructor.
exists (x, x0).
split; [ constructor; intuition | constructor; intuition ].
induction H.
induction H.
induction H.
induction H.
induction H0.
split.
constructor; exists a; intuition.
constructor; exists b; intuition.
Qed.

Theorem GenIntersection_Singleton: forall (S: Type) (a: Ensemble S), GenIntersection (Singleton a) = a.
Proof.
intros S a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
apply H; intuition.
constructor.
intros y H0.
induction H0.
intuition.
Qed.

Theorem GenUnion_Singleton: forall (S: Type) (a: Ensemble S), GenUnion (Singleton a) = a.
Proof.
intros S a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
intuition.
constructor.
exists a.
intuition.
Qed.

Theorem GenIntersection_Doubleton: forall (S: Type) (a b: Ensemble S), GenIntersection (Union (Singleton a) (Singleton b)) = Intersection a b.
Proof.
intros S a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
intuition.
induction H.
constructor.
intros y H1; repeat (induction H1); intuition.
Qed.

Theorem GenUnion_Doubleton: forall (S: Type) (a b: Ensemble S), GenUnion (Union (Singleton a) (Singleton b)) = Union a b.
Proof.
intros S a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
left; intuition.
right; intuition.
constructor.
induction H.
exists a; intuition.
exists b; intuition.
Qed.

Theorem GenIntersection_Union: forall (S: Type) (s: Ensemble S) (a b: Ensemble (Ensemble S)), In (Power_set1 (Power_set s)) a -> In (Power_set1 (Power_set s)) b -> GenIntersection (Union a b) = Intersection (GenIntersection a) (GenIntersection b).
Proof.
intros S s a b H H0.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H1.
induction H1.
repeat (induction H).
repeat (induction H0).
generalize (not_in_emptyset_singleton_inhabited (Ensemble S) X0 H3).
intros H4; induction H4.
generalize (H0 x0 H4); intros H5.
induction H5.
split.
constructor; intros; apply H1; left; intuition.
constructor; intros; apply H1; right; intuition.
induction H1.
constructor; intros.
induction H1; induction H2.
elim H3.
intros; apply H1; intuition.
intros; apply H2; intuition.
Qed.


Theorem GenUnion_Union: forall (S: Type) (a b: Ensemble (Ensemble S)), GenUnion (Union a b) = Union (GenUnion a) (GenUnion b).
Proof.
intros S a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
repeat (induction H).
left; constructor; exists x0; intuition.
right; constructor; exists x0; intuition.
repeat (induction H).
constructor; exists x0; split ; [ left; intuition | intuition ].
constructor; exists x0; split ; [ right; intuition | intuition ].
Qed.


Theorem GenIntersection_Union2: forall (S: Type) (s: Ensemble S) (a b: Ensemble (Ensemble S)), In (Power_set1 (Power_set s)) a -> In (Power_set1 (Power_set s)) b -> GenIntersection (Union a b) = GenIntersection (Union (Singleton (GenIntersection a)) (Singleton (GenIntersection b))).
Proof.
intros S s a b H H0.
rewrite GenIntersection_Doubleton.
rewrite (GenIntersection_Union S s a b); intuition.
Qed.

Theorem GenUnion_Union2: forall (S: Type) (a b: Ensemble (Ensemble S)), GenUnion (Union a b) = GenUnion (Union (Singleton (GenUnion a)) (Singleton (GenUnion b))).
Proof.
intros S a b.
rewrite GenUnion_Doubleton.
rewrite GenUnion_Union.
reflexivity.
Qed.

Theorem GenIntersection_lower_bound: forall (S: Type) (s t: Ensemble S) (u: Ensemble (Ensemble S)), In (Power_set1 (Power_set s)) u -> In u t -> Included (GenIntersection u) t.
Proof.
intros S s t u H H0.
unfold Included.
intros x H1.
induction H1; apply H1; intuition.
Qed.

Theorem GenIntersection_greatest_lower_bound: forall (S: Type) (u: Ensemble (Ensemble S)) (s v: Ensemble S), In (Power_set1 (Power_set s)) u -> Included v (Full_set S) -> (forall (t: Ensemble S), In u t -> Included v t) -> Included v (GenIntersection u).
Proof.
intros S u s v H H0 H1.
unfold Included; intros x H2.
constructor.
intros y H3.
apply (H1 y H3).
intuition.
Qed.

Theorem GenUnion_upper_bound: forall (S: Type) (u: Ensemble (Ensemble S)) (t: Ensemble S), In u t -> Included t (GenUnion u).
Proof.
intros S u t H.
unfold Included.
intros x H1.
constructor; exists t; intuition.
Qed.

Theorem GenIntersection_least_upper_bound: forall (S: Type) (u: Ensemble (Ensemble S)) (v: Ensemble S), Included v (Full_set S) -> (forall (t: Ensemble S), In u t -> Included t v) -> Included (GenUnion u) v.
Proof.
intros S u v H H0.
unfold Included; intros x H1.
induction H1.
induction H1.
apply H0 with x0; intuition.
Qed.
