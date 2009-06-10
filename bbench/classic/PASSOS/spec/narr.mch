/* narr
 * Author: andre
 * Creation date: qui jun 4 2009
 */
MACHINE
    narr
                            
VARIABLES                   
 myvar                       
INVARIANT                 
 myvar : 0..2 --> 0..1       
INITIALISATION            
 myvar := {0 |-> 0,1 |-> 1,2 |-> 1}  
END
