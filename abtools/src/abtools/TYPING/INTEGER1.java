//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : INTEGER1.java
// Description    : 
//


// June  2000
//       Creation
// March 2003
//       Add Reduce and Normalize
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
 
public class INTEGER1 extends INTEGER 
{
    /** Fonction de creation de base
     */
    public INTEGER1()  
    {
	setType("INTEGER1");
    }

    /** 
     * Methode demandant la normalisation du sous arbre.
     * Dans le cas des types simples, elle n'a aucun effet
     **/

    public ABType normalize ()
    {
	return new INTEGER();
    }

    public ABType clone ()
    {
       return new INTEGER1();
    }

    /** 
     * Fonction de Reduction
     **/

    public ABType reduce (ErrorMessage err)
    {
	return new INTEGER();
    }

} // End Of File INTEGER1.java
