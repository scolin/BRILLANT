MACHINE
	Integer2Bit

SEES
	   vhdltype


VARIABLES
	   BIT1_3
	 , BIT1_4
	 , BIT1_2
	 , BIT1_1
	 , Integ


DEFINITIONS
	"Integer2Bit.def"
	; "bhdl_type.def"


INVARIANT
	inv_Integer2Bit ( BIT1_3, BIT1_4, BIT1_2, BIT1_1, Integ ) 


INITIALISATION
	 BIT1_3, BIT1_4, BIT1_2, BIT1_1, Integ:( inv_Integer2Bit ( BIT1_3, BIT1_4, BIT1_2, BIT1_1, Integ ) 
) 

OPERATIONS
	type_Integer2Bit = 
	BEGIN
	      BIT1_3
	     ,BIT1_4
	     ,BIT1_2
	     ,BIT1_1
	     ,Integ
	      :( inv_Integer2Bit ( BIT1_3, BIT1_4, BIT1_2, BIT1_1, Integ ) 
)
	END


END
