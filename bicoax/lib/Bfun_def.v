(* Library about definitions for functions *)

Require Export Brel_thm.

(*
def partial.function A B f = f in (relation A B) & /\x (\/y (f (x,y) & /\z (f (x,z) -> z = y))).
def partial.injective A B f = (partial.function A B) f & /\x:A /\y,z:B (f (x,y) & f (x,z) -> y = z).
def partial.surjective A B f = (partial.function A B) f & /\y:B \/x:A (f (x,y)).
def partial.bijective A B f = partial.injective A B f & partial.surjective A B f.
def total.function A B f = f in (relation A B) & /\x:A (\/y:B (f (x,y) & /\z:B (f (x,z) -> z = y))).
def total.injective A B f = (total.function A B) f & /\x:A /\y,z:B (f (x,y) & f (x,z) -> y = z).
def total.surjective A B f = (total.function A B) f & /\y:B \/x:A (f (x,y)).
def total.bijective A B f = total.injective A B f & total.surjective A B f.

def Infix[5.0] A "+->" B = partial.function A B.
def Infix[5.0] A ">+>" B = partial.injective A B.
def Infix[5.0] A "+->>" B = partial.surjective A B.
def Infix[5.0] A ">+>>" B = partial.bijective A B.
def Infix[5.0] A "-->" B = total.function A B.
def Infix[5.0] A ">->" B = total.injective A B.
def Infix[5.0] A "-->>" B = total.surjective A B.
def Infix[5.0] A ">-->>" B = total.bijective A B.

def appP f x y = (f (x,y)).

def lInfix [4.95] f "app" x = Def \y (appP f x y).
*)