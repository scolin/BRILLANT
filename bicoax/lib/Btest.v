
Require Export Blib.

(* 
This definition for given sets seems better to me than the one of the BBook:

- It prevents casting from these sets to subsets of INT. Indeed these sets are numerable and
  their element are distincts, meaning that there is an isomorphism with (a subset of) INT, but 
  why equating to a subset of INT when it is not necessary ? The isomorphism can even
  be introduced in the refinement if it is needed.

- The Set sort of Coq has the desired property: the resulting datatype has its inhabitants different,
  and numerable. Plus Set is predicative, meaning that an algorithm for building elements of it 
  exist and are different. 
*) 

(* Enumerated set: stuff={a,b,c,d} *)

Inductive stuffT: Set :=
 | a: stuffT
 | b: stuffT
 | c: stuffT
 | d: stuffT.

Definition stuff := Full_set stuffT.

Theorem stuff1: In stuff a.
constructor.
Qed.

(* Abstract set: A *)

Parameter AT: Set.
Definition A:= Full_set AT.

