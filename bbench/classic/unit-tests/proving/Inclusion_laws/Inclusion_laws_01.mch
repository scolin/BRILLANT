MACHINE Inclusion_laws_01
SETS Typing_set
CONSTANTS s,t
PROPERTIES s <: Typing_set & t <: Typing_set
ASSERTIONS s >->> t <: s -->> t
END
