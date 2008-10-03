
Require Export Bgeneralized_union_inter.

(* Least fixpoint *)

Definition Bfix (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
  GenIntersection (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included (app f x applicable) x).

(* Greatest fixpoint *)

Definition BFIX (S: Type) (s: Ensemble S) (f: Ensemble (Ensemble S * Ensemble S)): Ensemble S :=
  GenUnion (fun x:(Ensemble S) => In (Power_set s) x /\ exists applicable:(In (partial_function (Power_set s) (Power_set s)) f /\ In (domain f) x), Included x (app f x applicable)).

