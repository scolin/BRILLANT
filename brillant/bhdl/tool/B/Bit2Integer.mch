MACHINE
	Bit2Integer

SEES
	   vhdltype


VARIABLES
	   CC
	 , Result
	 , BIT1_1
	 , BIT1_2
	 , BIT1_3
	 , BIT1_4


DEFINITIONS
	"Bit2Integer.def"
	; "bhdl_type.def"


INVARIANT
	inv_Bit2Integer ( CC, Result, BIT1_1, BIT1_2, BIT1_3, BIT1_4 ) 


INITIALISATION
	 CC, Result, BIT1_1, BIT1_2, BIT1_3, BIT1_4:( inv_Bit2Integer ( CC, Result, BIT1_1, BIT1_2, BIT1_3, BIT1_4 ) 
) 

OPERATIONS
	type_Bit2Integer = 
	BEGIN
	      CC
	     ,Result
	     ,BIT1_1
	     ,BIT1_2
	     ,BIT1_3
	     ,BIT1_4
	      :( inv_Bit2Integer ( CC, Result, BIT1_1, BIT1_2, BIT1_3, BIT1_4 ) 
)
	END


END
