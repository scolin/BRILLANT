MACHINE
	AddInteger

SEES
	   vhdltype


VARIABLES
	   SUM
	 , BB
	 , AA


DEFINITIONS
	"AddInteger.def"
	; "bhdl_type.def"


INVARIANT
	inv_AddInteger ( SUM, BB, AA ) 


INITIALISATION
	 SUM, BB, AA:( inv_AddInteger ( SUM, BB, AA ) 
) 

OPERATIONS
	type_AddInteger = 
	BEGIN
	      SUM
	     ,BB
	     ,AA
	      :( inv_AddInteger ( SUM, BB, AA ) 
)
	END


END
