//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : NAT1.java
// Description    : 
//


// June  2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class NAT1 extends NAT
{
    public ABType clone ()
    {
       return new NAT1();
    }

    /** Fonction de creation de base
     */
    public NAT1()  
    {
	setType("NAT1");
    }

} // End of File NAT1.java
