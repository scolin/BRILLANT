MACHINE
	Add_4Bits

SEES
	   vhdltype


VARIABLES
	   CC
	 , S1
	 , S4
	 , S3
	 , S2
	 , B4
	 , A4
	 , B3
	 , A3
	 , B2
	 , A2
	 , B1
	 , A1


DEFINITIONS
	"Add_4Bits.def"
	; "bhdl_type.def"


INVARIANT
	inv_Add_4Bits ( CC, S1, S4, S3, S2, B4, A4, B3, A3, B2, A2, B1, A1 ) 


INITIALISATION
	 CC, S1, S4, S3, S2, B4, A4, B3, A3, B2, A2, B1, A1:( inv_Add_4Bits ( CC, S1, S4, S3, S2, B4, A4, B3, A3, B2, A2, B1, A1 ) 
) 

OPERATIONS
	type_Add_4Bits = 
	BEGIN
	      CC
	     ,S1
	     ,S4
	     ,S3
	     ,S2
	     ,B4
	     ,A4
	     ,B3
	     ,A3
	     ,B2
	     ,A2
	     ,B1
	     ,A1
	      :( inv_Add_4Bits ( CC, S1, S4, S3, S2, B4, A4, B3, A3, B2, A2, B1, A1 ) 
)
	END


END
