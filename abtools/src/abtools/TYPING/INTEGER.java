//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : INTEGER.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Add Package structuration
//       Correct bug inheritance

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class INTEGER extends ABType
{
    /** Fonction de creation de base
     */
    public INTEGER()  
    {
	setType("INTEGER");
    }

    /**
     ** Methode demandant la normalisation du sous arbre.
       Dans le cas des types 
            INTEGER
	    INT
	    INT1
     
       on onbtient POW(INTEGER)

       Elle sera heritee par tous les descendants
    */

    public ABType normalize ()
    {
        return new POW(new INTEGER()); 
    }

    /** 
     * Fonction de Reduction
     **/

    public ABType reduce (ErrorMessage err)
    {
	return new INTEGER();
    }

    public ABType clone ()
    {
       return new INTEGER();
    }

} // End Of File INTEGER.java
