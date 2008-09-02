(* Library of theorems about products *)

Require Export Bprod_def.
Require Export Bset_thm.

(*

theorem prod002 /\A,B /\x:A /\y:B (A times B) (x,y).
intro 8.
elim H1.
axiom H.
axiom H0.
save.

theorem prod003 /\X,A,B,z (/\x:A /\y:B (z = (x,y) -> X) -> (A times B) z -> X).
intro 6.
elim H0 with /\x:A /\y:B (z = x,y -> X).
axiom H.
intro.
save.

theorem prod004 /\X,x,y,x',y' ((x = x' -> y = y' -> X) -> x,y = x',y' -> X).
intro 7.
elim H.
elim  x= x' & y = y'.
elim prod001.
axiom H0.
elim  x= x' & y = y'.
elim prod001.
axiom H0.
save.

claim prod005 /\A,B /\z:(A times B) \/!x (fstP z x).

claim prod006 /\A,B /\z:(A times B) \/!y (sndP z y).

claim prod007 /\x,y (fst (x,y) = x).

claim prod008 /\x,y (snd (x,y) = y).

claim prod009 /\A,B /\z:(A times B) A (fst z).

claim prod010 /\A,B /\z:(A times B) B (snd z).

claim prod011 /\A,B /\x:(A times B) fst x, snd x = x. 
*)

(* times + subseteq *)

(* unsolved
theorem times002 /\A,B,C,D (A subseteq C -> B subseteq D -> (A times B) subseteq (C times D)).
intro 4.
intro 2.
intro 2.
save.
*)

(* prj1 *)

(* untested
theorem prj1001 /\A,B (prj1 A times B = A).
*)

(* prj2 *)

(* untested
theorem prj2001 /\A,B (prj2 A times B = B).
*)
