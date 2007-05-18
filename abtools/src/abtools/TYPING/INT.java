//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : INT.java
// Description    : 
//


// June  2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class INT extends INTEGER 
{
    /** Fonction de creation de base
     */
    public INT()  
    {
	setType("INT");
    }

    /** 
     * Methode demandant la normalisation du sous arbre.
     * Dans le cas des types simples, elle n'a aucun effet
     **/

    public ABType normalize ()
    {
	return  new POW(new INTEGER());
    }

    public ABType clone ()
    {
       return new INT();
    }

    /** 
     * Fonction de Reduction
     **/

    public ABType reduce (ErrorMessage err)
    {
	return this.clone();
    }


} // End Of File INT.java
