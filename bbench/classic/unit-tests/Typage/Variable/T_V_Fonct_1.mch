/* 
   Description : Machine de test du typage
   Author : Boulanger jean-louis
*/

MACHINE
	T_V_Fonct_1
	
CONSTANTS
	n /* : NATURAL */
	
PROPERTIES
	n : NATURAL
	
VARIABLES
	f /* : PROD(RANGE(NAT,NATURAL),NATURAL) */
	
INVARIANT
	f :  1  .. n --> NATURAL
	
INITIALISATION
	f :( f :  1  .. n --> NATURAL ) 
	
END
 /* Begin AST Tree 
 ( MACHINE T_V_Fonct_1 ( CONSTANTS n ) ( PROPERTIES ( : n NATURAL ) ) ( VARIABLES f ) ( INVARIANT ( : f ( --> ( .. 1 n ) NATURAL ) ) ) ( INITIALISATION ( : f ( : f ( --> ( .. 1 n ) NATURAL ) ) ) ) )
    End AST Tree */
