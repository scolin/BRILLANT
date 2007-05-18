//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : ID.java
// Description    : 
//


// July 2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class ID extends ABType
{
    /** Fonction de creation de base
     */
    public ID()  
    {
	setType("ID");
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
       return new ID();
    }
                    
}   // End of File ID.java
