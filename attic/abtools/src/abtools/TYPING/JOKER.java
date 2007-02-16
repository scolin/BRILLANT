//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : JOKER.java
// Description    : Cette classe definit un type compatible avec tous les 
//                  autres types. 
//


// December 2001
//       Creation
// April    2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;

public class JOKER extends ABType
{
    /** Fonction de creation de base
     */
    public JOKER()  
    {
	setType("JOKER");
    }

   /** Methode demandant la normalisation du sous arbre.
        Dans le cas des types simples, elle n'a aucun effet
    */
    public ABType normalize ()
    {
        return new POW (this);
    }
                    
}   // End of File JOKER.java
