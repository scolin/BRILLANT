//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : STRUCT.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Restructuring and Packaging
// May 2007
//       Add cloning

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

	public ABType clone ()
	{
		return new STRUCT(membre1.clone());
	}
	
} // End Of File STRUCT.java
