MACHINE
	Mul2

SEES
	   vhdltype


VARIABLES
	   Modulo
	 , Integ
	 , Resul


DEFINITIONS
	"Mul2.def"
	; "bhdl_type.def"


INVARIANT
	inv_Mul2 ( Modulo, Integ, Resul ) 


INITIALISATION
	 Modulo, Integ, Resul:( inv_Mul2 ( Modulo, Integ, Resul ) 
) 

OPERATIONS
	type_Mul2 = 
	BEGIN
	      Modulo
	     ,Integ
	     ,Resul
	      :( inv_Mul2 ( Modulo, Integ, Resul ) 
)
	END


END
