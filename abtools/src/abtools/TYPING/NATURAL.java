//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : NATURAL.java
// Description    : 
//


// June 2000
//       Creation
// March 2003
//       Add Reduce operation 
// April 2004
//       Add Package structuration
//       Correct bug inheritance
// May 2007 
//       Add cloning

package abtools.TYPING;

import  abtools.DEBUGGING.*;

public class NATURAL extends INTEGER
{
    /** Fonction de creation de base
     */
    public NATURAL()  
    {
		setType("NATURAL");
    }


    /**
     ** Methode demandant la normalisation du sous arbre.
       Dans le cas des types 
            NAT 
	    NATURAL
	    NATURAL1
     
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

   public ABType clone()
   {
       return new NATURAL();
   }

} // End of File NATURAL.java
