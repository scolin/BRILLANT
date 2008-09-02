(* We use the definitions of bool as of Coq: cf theories/Init/Datatypes.v. *)

(* Wrt to the bphox library, "TRUE" is noted "true" (all lowercase), same goes for "false" *)

(* 
Theorems generated from the bool inductive datatype definition, in PhoX notation:
Proof.
B TRUE
B FALSE
/\X /\x (X TRUE -> X FALSE -> B x -> X x) (elimination principle)
/\x:B (x = TRUE or x = FALSE) (elimination principle, for reasoning by case
Hence in coq all the necessary theorems are produced by the definition.
*)