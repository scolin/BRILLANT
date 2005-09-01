
MACHINE
	not_0
	
OPERATIONS
	bb /* : Not Defined */ <-- mon_not ( yy /* : Not Defined */ )  = 
	PRE
			yy : BOOL
		THEN
		bb := not (yy) 
		END
		
	
	
END
 /* Begin AST Tree 
 ( MACHINE not_0 ( DEFINITIONS ( == ( ( aa xx ) ( not ( ( xx ) ) ) ) ( OPERATIONS ( = ( <-- bb ( ( mon_not yy ) ) ( PRE ( : yy BOOL ) ( := ( a_func_call bb ) ( not ( ) ) ) ) ) )
    End AST Tree */
