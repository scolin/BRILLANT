//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : Typing_ERROR.java
// Description    : A Bad type is introduced and generate an error.
//                  This error is propagate ....


// June 2000
//       Creation
// April 2004
//       Packaging and Restructuring
// July  2004
//       Finalizing
// May 2007
//       Add cloning

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.TYPING;

import  abtools.DEBUGGING.*;

public class Typing_ERROR extends ABType
{

    String Message;

    /** 
     * Fonction de creation de base
     **/

    public Typing_ERROR()  
    {
		super("Typing ERROR");
    }

    public Typing_ERROR(String error)  
    {
		super("Typing ERROR");
		Message = error;
    }

    /** 
     * Les informations utiles sont transformees en chaine de caractere
     * We specalize the inherited method
     **/

    public String toString ()
    {
		return getType() + "("+Message+")";
    }

	public ABType clone()
	{
		return this;
	}
	
} /* End of class Typing_ERROR */
