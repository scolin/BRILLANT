
(* This file contains notations and maybe theorems showing the equivalence
between B definitions and Coq's logical operators and such *)

Delimit Scope eB_scope with eB.

Notation "∀ x · P" := (forall x , P) (at level 200, x ident) : eB_scope.
Notation "∃ x · P" := (exists x , P) (at level 200, x ident) : eB_scope.
Notation "x ∨ y" := (x \/ y) (at level 86, left associativity) : eB_scope.
Notation "x ∧ y" := (x /\ y) (at level 81, left associativity) : eB_scope.
Notation "x ⇒ y" := (x -> y) (at level 91, no associativity): eB_scope.
Notation "x ⇔ y" := (x <-> y) (at level 96, no associativity): eB_scope.
Notation "⌉ x" := (~x) (at level 76, right associativity) : eB_scope.
Notation "'⊤'" := True (at level 5): eB_scope.
Notation "'⊥'" := False (at level 5): eB_scope.

(* TODO: ordered pairs should appear here ? *)
