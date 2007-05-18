//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : BOOL.java
// Description    : 
//


// June  2000
//       Creation
// April 2004
//       Restructuration and Packaging

package abtools.TYPING;

import abtools.DEBUGGING.*;
                 
public class BOOL extends ABType
{
    /** Fonction de creation de base
     */
    public BOOL()  
    {
	setType("BOOL");
    }

   /** Methode demandant la normalisation du sous arbre.
        Dans le cas des types simples, elle n'a aucun effet
    */
    public ABType normalize ()
    {
        return new POW (this);
    }

    public ABType clone ()
    {
	return new BOOL();
    }
                    
}   // End of File BOOL.java
