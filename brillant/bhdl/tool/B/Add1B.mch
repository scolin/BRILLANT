MACHINE
	Add1B

SEES
	   vhdltype


VARIABLES
	   CC_IN
	 , CC_OUT
	 , BB
	 , AA
	 , SS


DEFINITIONS
	"Add1B.def"
	; "bhdl_type.def"


INVARIANT
	inv_Add1B ( CC_IN, CC_OUT, BB, AA, SS ) 


INITIALISATION
	 CC_IN, CC_OUT, BB, AA, SS:( inv_Add1B ( CC_IN, CC_OUT, BB, AA, SS ) 
) 

OPERATIONS
	type_Add1B = 
	BEGIN
	      CC_IN
	     ,CC_OUT
	     ,BB
	     ,AA
	     ,SS
	      :( inv_Add1B ( CC_IN, CC_OUT, BB, AA, SS ) 
)
	END


END
