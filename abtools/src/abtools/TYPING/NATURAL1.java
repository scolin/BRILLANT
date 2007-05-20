//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : NATURAL1.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class NATURAL1 extends NATURAL
{
    public ABType clone ()
    {
       return new NATURAL1();
    }

    /** Fonction de creation de base
     */
    public NATURAL1()  
    {
		setType("NATURAL1");
    }


} // End Of File NATURAL1.java
