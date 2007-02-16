//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : STRUCT.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class STRUCT extends UNARY 
{

    /** Fonction de creation de base
     */
    public STRUCT()  
    {
	super();
	setType("STRUCT");
    }

    public STRUCT( ABType t1)  
    {
	super(t1);
	setType("STRUCT");
    }

} // End Of File STRUCT.java
