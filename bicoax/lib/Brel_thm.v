(* Library of theorems about set relations *)

Require Export Brel_def.
Require Export Bset_thm.
Require Export Bprod_thm.

(*
claim rel001 /\A,B /\R:(relation A B) (inv R) in (relation B A).
claim rel005 /\A,B /\R:(relation A B) (dom R) subseteq A.
claim rel006 /\A,B /\R:(relation A B) (ran R) subseteq B.
*)

(*
claim rel00 /\R (well.founded R -> /\X (\/x X x -> \/x (X x & /\y (X y -> ~ R (y,x))))).
*)

(*
claim rel007 /\A,B,C /\R:(relation A B) /\S:(relation B C) (relation A C) (R ; S).
*)

(* lexical order is well founded 

claim rel008 /\R,S (well.founded R -> well.founded S -> well.founded (lexical.order R S)). 
*)
