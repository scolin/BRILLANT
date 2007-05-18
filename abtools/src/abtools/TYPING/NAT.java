//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : NAT.java
// Description    : 
//


// June 2000
//       Creation
// March 2003
//       Add Normalize and Reduce specifics operations
// April 2004
//       Add Package structuration

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class NAT extends NATURAL
{
    /** Fonction de creation de base
     */
    public NAT()  
    {
	setType("NAT");
    }

    /** 
     * Methode demandant la normalisation du sous arbre.
     * Dans le cas des types simples, elle n'a aucun effet
     **/

    public ABType normalize ()
    {
	return new POW(new INTEGER());
    }

    public ABType clone ()
    {
       return new NAT();
    }

    /** 
     * Fonction de Reduction
     **/

    public ABType reduce (ErrorMessage err)
    {
	return new NATURAL();
    }

    // All NAT are NATURAL

} // End Of File NAT.java
