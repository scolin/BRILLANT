MACHINE Inclusion_laws_01
SETS Typing_set
CONSTANTS ss,tt
PROPERTIES ss <: Typing_set & tt <: Typing_set
ASSERTIONS ss >->> tt <: ss -->> tt
END
