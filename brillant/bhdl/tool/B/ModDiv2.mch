MACHINE
	ModDiv2

SEES
	   vhdltype


VARIABLES
	   intt
	 , Divid
	 , Modulo


DEFINITIONS
	"ModDiv2.def"
	; "bhdl_type.def"


INVARIANT
	inv_ModDiv2 ( intt, Divid, Modulo ) 


INITIALISATION
	 intt, Divid, Modulo:( inv_ModDiv2 ( intt, Divid, Modulo ) 
) 

OPERATIONS
	type_ModDiv2 = 
	BEGIN
	      intt
	     ,Divid
	     ,Modulo
	      :( inv_ModDiv2 ( intt, Divid, Modulo ) 
)
	END


END
