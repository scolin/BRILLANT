//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : ENUM.java
// Description    : 
//


// June 2000
//       Creation
// October 2000
//	 We change ENUM inherite of UNARY, for explicit introduce of type name
// April   2004
//       Packaging and Restructuring

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class ENUM extends UNARY
{
    /** Fonction de creation de base
     */
    public ENUM()  
    {
        super();
        setType("ENUM");      
    }
 
    public ENUM(ABType t1)  
    {
        super(t1);
        setType("ENUM");      
    }                        

} // End of ENUM.java
