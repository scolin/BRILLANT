(* Library about definitions for sequences *)

Require Export Brel_thm.

(* TODO: decide here to use the Lists of Coq and add a coercion to partial injection of N to whatever
the elements of the list are, or redefine the sequences as per the BBook *)

(* Import list. *)

(* seq = List *)

(* [] = nil *)

(* -> = :: *)

(* iseq *)

(* perm *)

(* interval *)

(* size *)

(* concatenation = @ *)

(* appending = gets *)

(*
Cst Infix[4.6] l "gets" e : list['a] -> 'a -> list['a]. 

claim insert.nil /\D /\x:D nil gets x  = x :: nil. 
claim insert.cons /\D /\x,y:D /\l:(List D) x::l gets y = x :: (l gets y). 
*)

(* revesing = rev *)

(*
Cst Prefix[4.6] "rev" l : list['a] -> list['a].

claim rev.nil rev nil = nil. 
claim rev.cons /\D /\x:D /\l:(List D) rev x::l = (rev l) gets x. 
*)

(* generalized concatenation *)

(* sum *)

(* prod *)

(* keep *)

(* cut *)

(* first = head *)

(* last *)

(* tail = tail *)

(* front *)
