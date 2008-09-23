
Require Export Bfunctions.

(* Generalized Union *)

Definition GenUnion (U:Type) (A: Ensemble (Ensemble U)): Ensemble U :=
  fun x: U => exists y:Ensemble U, In A y /\ In y x.

(* Generalized Intersection *)

Definition GenIntersection (U:Type) (A: Ensemble (Ensemble U)): Ensemble U :=
  fun x: U => forall (y:Ensemble U), In A y -> In y x.

(* Quantified Union *)

Definition QuantifiedUnion (U:Type) (P: U -> Prop) (E: U -> Ensemble U): Ensemble U :=
  fun x:U => exists y:U, P y /\ In (E y) x.

(* Quantified Intersection *)

Definition QuantifiedIntersection (U:Type) (P: U -> Prop) (E: U -> Ensemble U): Ensemble U :=
  fun x:U => forall y:U, P y -> In (E y) x.

(* Least fixpoint *)

Definition Bfix (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)) :=
  GenIntersection S (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable) x).

(* Greatest fixpoint *)

Definition BFIX (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)) :=
  GenUnion S (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable)).
