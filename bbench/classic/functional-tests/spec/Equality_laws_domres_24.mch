MACHINE Equality_laws_domres_24
SETS ss;tt
CONSTANTS rr,xx
PROPERTIES xx : ss & rr : ss <-> tt 
ASSERTIONS {xx} <| rr = {xx} * rr[{xx}]
END
