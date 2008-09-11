(* Definitions about general logic *)

(* As we use Coq's definitions this file will likely be empty *)
(* Library of theorems about general logic *)

(* Note: using type inference here leads to Type datatype instead of Prop. Hence it is better expliciting types here *)

Theorem imply001: forall (X Y Z:Prop), X -> (Y -> Z) -> (X -> Y) -> Z.
Proof.
intuition.
Qed.

Theorem equiv001: forall (X Y: Prop), (X -> Y) -> (Y -> X) -> (X <-> Y).
Proof.
intuition.
Qed.

Theorem equiv002: forall (X Y: Prop), (X <-> Y) -> (X -> Y).
Proof.
intuition.
Qed.

Theorem equiv003: forall (X Y: Prop), (X <-> Y) -> (Y -> X).
Proof.
intuition.
Qed.

Theorem equiv004: forall (X Y Z: Prop), ((X -> Y) -> (Y -> X) -> Z) -> ((X <-> Y) -> Z).
Proof.
intuition.
Qed.

Theorem or001: forall (A B C: Prop), (A \/ (B \/ C)) <-> ((A \/ B) \/ C).
Proof.
intuition.
Qed.

Theorem and001: forall (A B C: Prop), (A /\ (B /\ C)) <-> ((A /\ B) /\ C).
Proof.
intuition.
Qed.

(*
Kept for reference purposes:
theorem choice001 /\X /\x:X (/\y:X y = x -> Def (\z X z) = x).
*)
