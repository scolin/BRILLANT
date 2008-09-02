(* Library of theorems about integers *)

Require Export Bnum_def.

(* zero
theorem nat010 N zero.
theorem int010 Z zero.
Not necessary: Z0 belongs to all constructs, thanks to coercions
*)

(*
successor
theorem nat011 /\n:N N (succ n).
theorem int011 /\n:Z Z (succ n).
theorem succ001 /\X /\x,y:Z ((x = y -> X) -> succ x = succ y -> X).
*)

(* successor *)
Theorem succ001: forall (X: Prop) (x y:Z), (x = y -> X) -> Zsucc x = Zsucc y -> X.
intros.
apply H; apply Zsucc_inj.
tauto.
Qed.

(*
predecessor
theorem int012 /\n:Z Z (pred n).
theorem pred001 /\X /\x,y:Z ((x = y -> X) -> pred x = pred y -> X).
*)

Theorem pred001: forall (X: Prop) (x y:Z), (x = y -> X) -> Zpred x = Zpred y -> X.
intros.
apply H; apply int002.
tauto.
Qed.

(*
naturals are part of integers
theorem int013 /\n:N Z n.
*)

Theorem int013: forall (n: bN), (exists z:Z, z = n).
intros.
elim n.
exists Z0.
intuition.
intros.
exists (Zpos p).
intuition.
Qed.


(*
integers normal form
*)

Theorem int014: forall (X:Z -> Prop) (n: Z), (X 0 -> (forall (m:Z), X m -> X (Zsucc m)) -> (forall (m:Z), X m -> X (Zpred m)) -> X n).
intros.
induction n.
tauto.
apply (Pind (fun p:_ => X (Zpos p))).
apply (H0 (Z0)).
assumption.
intros.
replace (Zpos (Psucc n)) with (Zsucc (Zpos n)).
apply H0; assumption.
symmetry; apply Zpos_succ_morphism.
apply (Pind (fun p:_ => X (Zneg p))).
unfold Zpred in H1.
replace (-1) with (0 + Zneg 1).
apply H1; assumption.
ring.
intros.
replace (Zneg (Psucc n)) with (Zpred (Zneg n)).
apply H1; assumption.
simpl.
replace (Pplus n 1) with (Psucc n).
reflexivity.
apply Pplus_one_succ_r.
Qed.

(* SC: Does not make much sense ?!
theorem int015 /\X /\n ((n = zero -> X zero) -> /\m:Z  (n = succ m -> X (succ m)) -> /\m:Z  (n = pred m -> X (pred m)) -> Z n -> X n).
*)

(* TODO
unicity of the last element of a relation defined by induction on integers
claim recint000 /\c,f,g /\n:Z \/!z (recintP c f g n z).
*)

(* TODO
function defined by induction on integers
theorem recint001 /\f,g,c recint c f g zero = c.
theorem recint002 /\f,g,c /\n:Z recint c f g (succ n) = f n (recint c f g n).
theorem recint003 /\f,g,c /\n:Z recint c f g (pred n) = g n (recint c f g n).
unsolved
theorem recint004 /\X,Y /\f,g:(Z => X => X) /\c:X /\n:Z X (recint c f g n).
*)


(*
successor and predecessor 
*)

Theorem succpred001: forall (n:Z), Zsucc (Zpred n) = Zpred (Zsucc n).
intros.
replace (Zsucc (Zpred n)) with n by Zsucc_pred.
replace (Zpred (Zsucc n)) with n by Zpred_succ.
reflexivity.
apply Zpred_succ.
apply Zsucc_pred.
Qed.

Theorem succpred002: forall (n:Z), Zsucc n <> n.
intros.
cut (n <> Zsucc n).
intuition.
apply Zsucc_discr.
Qed.

Theorem succpred003: forall (n:Z), Zpred n <> n.
intros.
apply Zlt_not_eq.
apply Zlt_pred.
Qed.

Theorem succpred004: forall (n:Z), Zsucc (Zsucc n) <> n.
intros.
cut (n <> Zsucc (Zsucc n)).
intuition.
apply Zlt_not_eq.
apply Zlt_lt_succ.
apply Zlt_succ.
Qed.

Theorem succpred005: forall (n:Z), Zpred (Zpred n) <> n.
intros.
apply Zlt_not_eq.
apply Zlt_trans with (Zpred n).
apply Zlt_pred.
apply Zlt_pred.
Qed.


(*
one
theorem one001 Z one.
*)

Theorem one002: 1 <> 0.
discriminate.
Qed.

(*
two
theorem two001 Z two.
*)

Theorem two002: 2 <> 1.
discriminate.
Qed.

Theorem two003: 2 <> 0.
discriminate.
Qed.

(*
addition
*)

Theorem plus001: forall (n:Z), n + 0 = n.
intros.
ring.
Qed.

Theorem plus002: forall (n m:Z), (n + Zsucc m = Zsucc (n + m)).
intros.
ring.
Qed.

Theorem plus003: forall (n m:Z), (n + Zpred m = Zpred (n + m)).
intros.
unfold Zpred.
ring.
Qed.

(* Not useful
theorem plus004 /\n,m:Z Z (n plus m). 
*)

Theorem plus005: forall (n:Z), 0 + n = n.
intros.
ring.
Qed.

Theorem plus006: forall (n m:Z), (Zsucc m + n = Zsucc (m + n)).
intros.
ring.
Qed.

Theorem plus007: forall (n m:Z), (Zpred m + n = Zpred (m + n)).
intros.
unfold Zpred.
ring.
Qed.

Theorem plus008: forall (n m:Z), (n + m = m + n).
intros.
ring.
Qed.

Theorem plus010: forall (m n v:Z), (v + m = v + n -> m = n).
intros.
apply Zplus_reg_l with v.
exact H.
Qed.

Theorem plus011: forall (X: Prop) (m n v:Z), ((m = n -> X) -> v + m = v + n -> X).
intros.
apply H; apply plus010 with v.
exact H0.
Qed.

Theorem plus012: forall (m n v:Z), (m + v = n + v -> m = n).
intros.
cut (-v + (m+v) = -v + (n+v)).
rewrite Zplus_permute.
rewrite (Zplus_comm (- v) v).
rewrite Zplus_opp_r.
rewrite Zplus_permute.
rewrite (Zplus_comm (- v) v).
rewrite Zplus_opp_r.
do 2 rewrite Zplus_0_r.
trivial.
apply Zplus_eq_compat.
reflexivity.
assumption.
Qed.

Theorem plus013: forall (X: Prop) (m n v:Z), ((m = n -> X) -> m + v = n + v -> X).
intros.
apply H; apply plus012 with v.
exact H0.
Qed.

Theorem plus014: forall (x:Z), x + 1 = Zsucc x.
intros.
ring.
Qed.

Theorem plus015: forall (x:Z), 1 + x = Zsucc x.
intros.
ring.
Qed.

Theorem plus016: forall (x:Z), x + 2 = Zsucc (Zsucc x).
intros.
ring.
Qed.

Theorem plus017: forall (x:Z), 2 + x = Zsucc (Zsucc x).
intros.
ring.
Qed.

Theorem plus018: forall (x y z:Z), (x = y -> x + z = y + z).
intros.
apply Zplus_eq_compat; [ assumption | reflexivity ].
Qed.

Theorem plus019: forall (x y z:Z), (x = y -> z + x = z + y).
intros.
apply Zplus_eq_compat; [ reflexivity | assumption ].
Qed.

Theorem plus020: forall (m n v:Z), m + (n + v) = (m + n) + v.
intros.
ring.
Qed.

Theorem plus021: forall (m n v:Z), m + (n + v) = (n + m) + v.
intros.
ring.
Qed.

Theorem plus022: forall (m n v:Z), m + (n + v) = (m + v) + n.
intros.
ring.
Qed.

Theorem plus023: forall (m n v:Z), m + (n + v) = (v + m) + n.
intros.
ring.
Qed.

Theorem plus024: forall (m n v:Z), m + (n + v) = (n + v) + m.
intros.
ring.
Qed.

Theorem plus025: forall (m n v:Z), m + (n + v) = (v + n) + m.
intros.
ring.
Qed.

Theorem plus026: forall (m n v:Z), (m + n + v = m + v + n).
intros.
ring.
Qed.

Theorem plus027: forall (m n v:Z), (m + n + v = n + m + v).
intros.
ring.
Qed.

Theorem plus028: forall (m n v:Z), (m + n + v = n + v + m).
intros.
ring.
Qed.

Theorem plus029: forall (m n v:Z), (m + n + v = v + m + n).
intros.
ring.
Qed.

Theorem plus030: forall (m n v:Z), (m + n + v = v + n + m).
intros.
ring.
Qed.


(*
substraction
theorem sub001 /\n:Z n sub zero = n.
theorem sub002 /\n,m:Z (n sub succ m = pred (n sub m)).
theorem sub003 /\n,m:Z (n sub pred m = succ (n sub m)).
theorem sub004 /\n,m:Z Z (n sub m).
theorem sub005 /\n:Z zero sub n = opp n.
theorem sub006 /\m,n:Z succ m sub n = succ (m sub n).
theorem sub007 /\m,n:Z pred m sub n = pred (m sub n).
theorem sub008 /\m,n,v:Z (m plus n) sub v = (m sub v) plus n.
theorem sub009 /\m,n,v:Z (m sub n) plus v = m sub (n sub v).
theorem sub010 /\m,n,v:Z (m sub n) sub v = m sub (n plus v).
theorem sub011 /\m,n,v:Z (v sub m sub n = v sub n sub m).
theorem sub012 /\m,n,v:Z (v sub (m sub n) = v sub m plus n).
theorem sub013 /\m,n,v:Z (v sub (m plus n) = v sub m sub n).
theorem sub014 /\m,n,v:Z (v plus (m sub n) = v plus m sub n).
theorem sub015 /\m,n,v:Z (m = n -> m sub v = n sub v).
theorem sub016 /\m,n,v:Z (m = n -> m sub v = n sub v).

multiplication
theorem mult001 /\n:Z n mult zero = zero.
theorem mult002 /\n,m:Z (n mult succ m = n mult m plus n).
theorem mult003 /\n,m:Z (n mult pred m = n mult m sub n).
theorem mult004 /\n,m:Z Z (n mult m).
theorem mult005 /\n:Z (zero mult n = zero).
theorem mult006 /\m,n:Z (succ m mult n = m mult n plus n).
theorem mult007 /\m,n:Z (pred m mult n = m mult n sub n).
theorem mult008 /\m,n:Z (m mult n = n mult m).
theorem mult009 /\m,n,v:Z m mult (n plus v) = m mult n plus m mult v.
theorem mult010 /\m,n,v:Z (n plus v) mult m = n mult m plus v mult m.
theorem mult011 /\m,n,v:Z m mult (n sub v) = m mult n sub m mult v.
theorem mult012 /\m,n,v:Z (m sub n) mult v = m mult v sub n mult v.
theorem mult013 /\m,n,v:Z m mult (n mult v) = (m mult n) mult v.
theorem mult014 /\m,n,v:Z m mult (n mult v) = (m mult v) mult n.
theorem mult015 /\m,n,v:Z m mult (n mult v) = (n mult m) mult v.
theorem mult016 /\m,n,v:Z m mult (n mult v) = (n mult v) mult m.
theorem mult017 /\m,n,v:Z m mult (n mult v) = (v mult m) mult n.
theorem mult018 /\m,n,v:Z m mult (n mult v) = (v mult n) mult m.
theorem mult019 /\m,n,v:Z m mult n mult v = m mult v mult n.
theorem mult020 /\m,n,v:Z m mult n mult v = n mult m mult v.
theorem mult021 /\m,n,v:Z m mult n mult v = n mult v mult m.
theorem mult022 /\m,n,v:Z m mult n mult v = v mult m mult n.
theorem mult023 /\m,n,v:Z m mult n mult v = v mult n mult m.

opposite
theorem opp001 opp zero = zero.
theorem opp002 /\n:Z opp succ n = pred (opp n).
theorem opp003 /\n:Z opp pred n = succ (opp n).
theorem opp004 /\n:Z Z (opp n).
theorem opp005 /\n:Z opp n = zero sub n.
theorem opp006 /\n:Z opp (opp n) = n.
claim opp007 /\m,n:Z (opp m) plus (opp n) = opp (m plus n).
claim opp008 /\m,n:Z opp m plus n = opp (m sub n).
claim opp009 /\m,n:Z m plus opp n = m sub n.
claim opp010 /\m,n:Z opp m sub opp n = n sub m.
claim opp011 /\m,n:Z opp m sub n = m plus n.
claim opp012 /\m,n:Z m sub opp n = opp (m plus n).
claim opp013 /\m,n:Z opp m mult opp n = m mult n.
claim opp014 /\m,n:Z opp m mult n = opp (m mult n).
claim opp015 /\m,n:Z m mult opp n = opp (m mult n).

division
claim div000 /\x,y:Z \/!z:Z (divP x y z).

exponentiation
theorem exp001 /\n:Z n exp zero = one.
theorem exp002 /\n,m:Z (n exp succ m = n exp m mult n).
theorem exp003 /\n,m:Z (n exp pred m = n exp m div n).

modulo

odd

even

card
claim card001 card emptyset = zero.
claim card002 card emptyset <= one. 
claim card003 /\x (card (singleton x) = one).
claim card004 /\X /\n:N ((card X = n) or (card X <= n) -> card X <= (succ n)).
TODO: card in a set-related library

<=
theorem leq001 /\n:Z n <= n.
theorem leq002 /\m,n:Z (zero <= one).
theorem leq003 /\m,n:Z (one <= two).
claim leq004 /\m,n:Z (m <= n -> succ m <= succ n).
claim leq005 /\m,n:Z (m <= n -> pred m <= pred n).
claim leq006 /\m,n:Z (m <= n -> m <= succ n).
claim leq007 /\m,n:Z (m <= n -> pred m <= n).
claim leq008 /\m,n,v:Z (m <= n -> n <= v -> m <= v).
claim leq009 /\m,n:Z (m <= n or n <= m).

<
theorem lneq001 /\m,n:Z (zero < one).
theorem lneq002 /\m,n:Z (one < two).

inf
claim inf001 /\X \/!x (infP X x).

sup
claim sup001 /\X \/!x (supP X x).

min
claim min001 /\x,y:Z (x <= y -> (min x y = x)).

max
claim max001 /\x,y:Z (x <= y -> (max x y = y)).

interval
maximum implementable integer
minimum implementable integer

set of implementables naturals
set of implementables naturals differents from zero
set of implementables integers
set of implementables integers differents from zero
TODO: set-related integer theorems go in a more integrated library
*)
