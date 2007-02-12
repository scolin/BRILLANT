MACHINE
	InitZero

SEES
	   vhdltype


VARIABLES
	   LZero


DEFINITIONS
	"InitZero.def"
	; "bhdl_type.def"


INVARIANT
	inv_InitZero ( LZero ) 


INITIALISATION
	 LZero:( inv_InitZero ( LZero ) 
) 

OPERATIONS
	type_InitZero = 
	BEGIN
	      LZero
	      :( inv_InitZero ( LZero ) 
)
	END


END
