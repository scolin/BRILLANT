//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : INTEGER.java
// Description    : 
//


// June 2000
//       Creation

                 
public class INTEGER extends NAT
{
    /** Fonction de creation de base
     */
    public INTEGER()  
    {
	setType("INTEGER");
    }

    public Type normalize ()
    {
        return new POW(new INTEGER()); 
    }

    /** 
     * Fonction de Reduction
     **/

    public Type reduce (ErrorMessage err)
    {
	return new INTEGER();
    }




}
