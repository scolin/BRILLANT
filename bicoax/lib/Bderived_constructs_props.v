(*
    Copyright (c) 2008 Samuel Colin

    This file is part of BiCoax.

    BiCoax is free software: you can redistribute it and/or modify
    it under the terms of the GNU General Public License as published by
    the Free Software Foundation, either version 3 of the License, or
    (at your option) any later version.

    BiCoax is distributed in the hope that it will be useful,
    but WITHOUT ANY WARRANTY; without even the implied warranty of
    MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
    GNU General Public License for more details.

    You should have received a copy of the GNU General Public License
    along with BiCoax.  If not, see <http://www.gnu.org/licenses/>.
*)


Require Export Bderived_constructs.

Open Scope eB_scope.

Theorem absorption_1: forall (U: Type) (a b: Ensemble U), (a ∩ (a ∪ b)) = a.
Proof.
intros U a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; intuition.
constructor; [ intuition | left; intuition].
Qed.

Theorem absorption_2: forall (U: Type) (a b: Ensemble U), (a ∪ (a ∩ b)) = a.
Proof.
intros U a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
intuition.
induction H; intuition.
left; intuition.
Qed.

Theorem absorption_3: forall (U: Type) (a: Ensemble U), (∅ ∩ a) = ∅.
Proof.
intros U a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; intuition.
contradiction.
Qed.

Theorem absorption_4: forall (U: Type) (s a: Ensemble U), Included a s -> (s ∪ a) = s.
Proof.
intros U a b H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
intuition.
apply H; intuition.
left; intuition.
Qed.

Theorem absorption_5: forall (U: Type) (a: Ensemble U), (∅ ∖ a) = ∅.
Proof.
intros U a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
intuition.
contradiction.
Qed.

Theorem absorption_6: forall (U: Type) (a: Ensemble U), (a ∖ ∅) = a.
Proof.
intros U a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; intuition.
constructor.
intuition.
intros H0; contradiction.
Qed.

Theorem associativity_1: forall (U: Type) (a b c: Ensemble U), ((a ∪ b) ∪ c) = (a ∪ (b ∪ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
left; intuition.
right; left; intuition.
right; right; intuition.
induction H.
left; left; intuition.
induction H.
left; right; intuition.
right; intuition.
Qed.

Theorem associativity_2: forall (U: Type) (a b c: Ensemble U), ((a ∩ b) ∩ c) = (a ∩ (b ∩ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
constructor; [ intuition | constructor; intuition ].
induction H.
induction H0.
constructor; [ constructor; intuition | intuition ].
Qed.

Theorem commutativity_1: forall (U: Type) (a b: Ensemble U), (a ∪ b) = (b ∪ a).
Proof.
intros U a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; [ right; intuition | left; intuition ].
induction H; [ right; intuition | left; intuition ].
Qed.

Theorem commutativity_2: forall (U: Type) (a b: Ensemble U), (a ∩ b) = (b ∩ a).
Proof.
intros U a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; constructor; intuition.
induction H; constructor; intuition.
Qed.

Theorem de_Morgan_1: forall (U: Type) (s a b: Ensemble U), (s ∖ (a ∪ b)) = ((s ∖ a) ∩ (s ∖ b)).
Proof.
intros U s a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
constructor.
constructor.
intuition.
intros H1; apply H0; left; intuition.
constructor.
intuition.
intros H1; apply H0; right; intuition.
induction H.
induction H; induction H0.
constructor.
intuition.
intros H3; induction H3.
apply H1; intuition.
apply H2; intuition.
Qed.

Theorem de_Morgan_2: forall (U: Type) (s a b: Ensemble U), (s ∖ (a ∩ b)) = ((s ∖ a) ∪ (s ∖ b)).
Proof.
intros U s a b.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
assert ( ~(In a x) \/ ~(In b x)).
apply not_and_or.
intros H1; apply H0; constructor; intuition.
induction H1.
left; constructor; intuition.
right; constructor; intuition.
induction H; induction H.
constructor.
intuition.
intros H1; apply H0; induction H1; intuition.
constructor.
intuition.
intros H1; apply H0; induction H1; intuition.
Qed.

Theorem distributivity_1: forall (U: Type) (a b c: Ensemble U), (a ∩ (b ∪ c)) = ((a ∩ b) ∪ (a ∩ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H0.
left; constructor; intuition.
right; constructor; intuition.
induction H; induction H.
constructor; [ intuition | left; intuition ].
constructor; [ intuition | right; intuition ].
Qed.

Theorem distributivity_2: forall (U: Type) (a b c: Ensemble U), (a ∪ (b ∩ c)) = ((a ∪ b) ∩ (a ∪ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
constructor; left; intuition.
induction H.
constructor; right; intuition.
induction H.
induction H.
left; intuition.
induction H0.
left; intuition.
right; constructor; intuition.
Qed.

Theorem distributivity_3: forall (U: Type) (a b c: Ensemble U), (a ∖ (b ∪ c)) = ((a ∖ b) ∩ (a ∖ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
constructor; constructor.
intuition.
intros H1; apply H0; left; intuition.
intuition.
intros H1; apply H0; right; intuition.
induction H.
induction H; induction H0.
constructor.
intuition.
intros H3; induction H3; [ apply H1; intuition | apply H2; intuition ].
Qed.

Theorem distributivity_4: forall (U: Type) (a b c: Ensemble U), (a ∖ (b ∩ c)) = ((a ∖ b) ∪ (a ∖ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
assert ( ~(In b x) \/ ~(In c x)).
apply not_and_or.
intros H1; apply H0; constructor; intuition.
induction H1.
left; constructor; intuition.
right; constructor; intuition.
induction H; induction H.
constructor.
intuition.
intros H1; induction H1; apply H0; intuition.
constructor.
intuition.
intros H1; induction H1; apply H0; intuition.
Qed.

Theorem distributivity_5: forall (U: Type) (a b c: Ensemble U), (a ∖ (b ∖ c)) = ((a ∖ b) ∪ (a ∩ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
assert (~(In b x) \/ (In c x)).
apply imply_to_or.
intros.
apply NNPP; intros H2.
apply H0.
constructor; intuition.
induction H1.
left; constructor; intuition.
right; constructor; intuition.
induction H; induction H.
constructor.
intuition.
intros H1; apply H0.
induction H1; intuition.
constructor.
intuition.
intros H1.
induction H1; contradiction.
Qed.

Theorem distributivity_6: forall (U: Type) (a b c: Ensemble U), ((a ∪ b) ∖ c) = ((a ∖ c) ∪ (b ∖ c)).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
left; constructor; intuition.
right; constructor; intuition.
induction H; induction H.
constructor.
left; intuition.
intuition.
constructor.
right; intuition.
intuition.
Qed.

Theorem distributivity_7: forall (U: Type) (a b c: Ensemble U), ((a ∩ b) ∖ c) = ((a ∖ c) ∩ b).
Proof.
intros U a b c.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; induction H.
constructor; [ constructor; intuition | intuition].
induction H; induction H.
constructor; [ constructor; intuition | intuition ].
Qed.

Theorem distributivity_8: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), ((a ∪ b) × t) = ((a × t) ∪ (b × t)).
Proof.
intros U V a b t.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
left; constructor; intuition.
right; constructor; intuition.
induction H.
induction H; constructor; [ left; intuition | intuition ].
induction H; constructor; [ right; intuition | intuition ].
Qed.

Theorem distributivity_9: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), ((a ∩ b) × t) = ((a × t) ∩ (b × t)).
Proof.
intros U V a b t.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
constructor; constructor; intuition.
induction H.
inversion H.
inversion H0.
assert (a0 = a1).
assert ((a0, b0) = (a1, b1)).
rewrite H3; rewrite H6; intuition.
injection H7; intuition.
constructor.
constructor; [ intuition | rewrite H7; intuition ].
intuition.
Qed.

Theorem distributivity_10: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), ((a ∖ b) × t) = ((a × t) ∖ (b × t)).
Proof.
intros U V a b t.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H.
constructor.
constructor; intuition.
intros H2; apply H1; inversion H2; intuition.
induction H.
induction H.
constructor.
constructor.
intuition.
intros H2; apply H0; constructor; intuition.
intuition.
Qed.

Theorem distributivity_11: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), (t × (a ∪ b)) = ((t × a) ∪ (t × b)).
Proof.
intros U V a b t.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H0.
left; constructor; intuition.
right; constructor; intuition.
induction H; induction H.
constructor; [ intuition | left; intuition ].
constructor; [ intuition | right; intuition ].
Qed.

Theorem distributivity_12: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), (t × (a ∩ b)) = ((t × a) ∩ (t × b)).
Proof.
intros U V a b t.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H0.
constructor; constructor; intuition.
induction H.
induction H; inversion H0.
constructor; intuition.
Qed.

Theorem distributivity_13: forall (U V: Type) (a b: Ensemble U) (t: Ensemble V), (t × (a ∖ b)) = ((t × a) ∖ (t × b)).
Proof.
intros U V a b t.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H.
induction H0.
constructor.
constructor; intuition.
intros H2; apply H1; inversion H2; intuition.
induction H.
induction H.
constructor.
intuition.
constructor.
intuition.
intros H2; apply H0; constructor; intuition.
Qed.

Theorem double_complementation_1: forall (U: Type) (s a: Ensemble U), Included a s -> a = (s ∖ (s ∖ a)).
Proof.
intros U s a H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
constructor.
apply H; intuition.
intros H1; induction H1; contradiction.
induction H0.
apply NNPP; intros H2; apply H1; constructor; intuition.
Qed.

Theorem empty_set_1: forall (U: Type) (s: Ensemble U), (s ∖ s) = ∅.
Proof.
intros U s.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; contradiction.
contradiction.
Qed.

Theorem excluded_middle_1: forall (U: Type) (s a: Ensemble U), Included a s -> (a ∪ (s ∖ a)) = s.
Proof.
intros U s a H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
apply H; intuition.
induction H0; intuition.
assert (In a x \/ In (Setminus s a) x).
apply NNPP; intros H1.
generalize (not_or_and (In a x) (In (Setminus s a) x) H1); intros H2.
induction H2.
apply H3; constructor; intuition.
induction H1.
left; intuition.
right; intuition.
Qed.

Theorem excluded_middle_2: forall (U: Type) (s a: Ensemble U), Included a s -> (a ∩ (s ∖ a)) = ∅.
Proof.
intros U s a H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0.
induction H1; contradiction.
contradiction.
Qed.

Theorem idempotence_1: forall (U: Type) (a: Ensemble U), (a ∪ a) = a.
Proof.
intros U a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; intuition.
left; intuition.
Qed.

Theorem idempotence_2: forall (U: Type) (a: Ensemble U), (a ∩ a) = a.
Proof.
intros U a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; intuition.
split; intuition.
Qed.

Theorem inclusion_1: forall (U: Type) (a b: Ensemble U), a ⊆ (a ∪ b).
Proof.
intros U a b.
intros x H.
left; intuition.
Qed.

Theorem inclusion_2: forall (U: Type) (a b: Ensemble U), (a ∩ b) ⊆ a.
Proof.
intros U a b.
intros x H.
induction H; intuition.
Qed.

Theorem inclusion_3: forall (U: Type) (s a b c: Ensemble U), Included a s -> Included b s -> Included c s -> (((a ∩ b) ⊆ c) ⇔ (a ⊆ ((s ∖ b) ∪ c))).
Proof.
intros U s a b c H H0 H1.
split; intros H2.
intros x H3.
assert (In b x \/ ~(In b x)).
apply classic.
induction H4.
right.
apply H2; constructor; intuition.
left.
constructor; intuition.
intros x H3.
induction H3.
generalize (H2 x H3); intros H5.
induction H5.
induction H5.
contradiction.
intuition.
Qed.

Theorem monotonicity_1: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((a ∩ b) ⊆ (a ∩ c)).
Proof.
intros U a b c H.
intros x H0.
induction H0.
intuition.
Qed.

Theorem monotonicity_2: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((a ∪ b) ⊆ (a ∪ c)).
Proof.
intros U a b c H.
intros x H0.
induction H0; intuition.
Qed.

Theorem monotonicity_3: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((b ∖ a) ⊆ (c ∖ a)).
Proof.
intros U a b c H.
intros x H0.
induction H0; intuition.
Qed.

Theorem monotonicity_4: forall (U: Type) (a b c: Ensemble U), (b ⊆ c) ⇒ ((a ∖ c) ⊆ (a ∖ b)).
Proof.
intros U a b c H.
intros x H0.
induction H0; intuition.
Qed.

Theorem monotonicity_5: forall (U: Type) (s b c: Ensemble U), (b ⊆ c) ⇒ ((s ∖ c) ⊆ (s ∖ b)).
Proof.
intros U a b c H.
intros x H0.
induction H0; intuition.
Qed.

Theorem neutral_element_1: forall (U: Type) (a: Ensemble U), (a ∪ ∅) = a.
Proof.
intros U a.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H.
induction H; [ intuition | contradiction ].
left; intuition.
Qed.

Theorem neutral_element_2: forall (U: Type) (s a: Ensemble U), Included a s -> (a ∩ s) = a.
Proof.
intros U s a H.
apply Extensionality_Ensembles; unfold Same_set, Included; split; intros x H0.
induction H0; intuition.
intuition.
Qed.


Close Scope eB_scope.
