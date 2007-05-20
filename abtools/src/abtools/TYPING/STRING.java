//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : STRING.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and Restructuring
// May 2007
//       Add cloning

package abtools.TYPING;

import  abtools.DEBUGGING.*;
   
public class STRING extends ABType
{
    /** Fonction de creation de base
     */
    public STRING()  
    {
		setType("STRING");
    }

    public ABType clone ()
    {
       return new STRING();
    }


} // End Of File STRING.java
