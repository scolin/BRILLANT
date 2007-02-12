MACHINE
	TestEnumerate

SEES
	   vhdltype


VARIABLES
	   AColor


DEFINITIONS
	"TestEnumerate.def"
	; "bhdl_type.def"


INVARIANT
	inv_TestEnumerate

INITIALISATION
	 AColor:( inv_TestEnumerate) 

OPERATIONS
	type_TestEnumerate = 
	BEGIN
	      AColor
	      :( inv_TestEnumerate)
	END


END
