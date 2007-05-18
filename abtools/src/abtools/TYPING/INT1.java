//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : INT1.java
// Description    : 
//


// June  2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class INT1 extends INT
{
    /** Fonction de creation de base
     */
    public INT1()  
    {
	setType("INT1");
    }

    public ABType clone ()
    {
       return new INT1();
    }

} // End Of File INT1.java
