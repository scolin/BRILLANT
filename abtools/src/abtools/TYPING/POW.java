//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : POW.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and restructuring
// May 2007
//       Add cloning

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class POW extends UNARY 

{
    /** Fonction de creation de base
     */
    public POW()  
    {
		super();
		setType("POW");
    }

    public POW( ABType t1)  
    {
		super(t1);
		setType("POW");
    }

} // End Of File POW.java
