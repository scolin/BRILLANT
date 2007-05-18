/* 
   Description : Machine de test du typage
   Author : Boulanger jean-louis
*/

MACHINE
         T_V_Fonct
	
VARIABLES
	f
	
INVARIANT
	f :  1  .. 10 --> NATURAL
	
INITIALISATION
	f ::  (  1  .. 10 --> NATURAL ) 
	
END
