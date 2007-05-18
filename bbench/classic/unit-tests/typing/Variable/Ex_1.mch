MACHINE
	Ex_1

VARIABLES
	PP, tt

INVARIANT
	tt : NAT
&	PP : NAT
&	PP =  +tt

INITIALISATION
tt, PP 
	:(
		tt : NAT
	&	PP : NAT
	&	PP = +tt
	)	
END
