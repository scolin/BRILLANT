//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : UNARY.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and Restructuring
// May 2007
//       Add cloning

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class UNARY extends ABType

{
    ABType membre1;

    /** Fonction de creation de base
     */
    public UNARY()  
    {
		super("UNARY");
		membre1 = new ABType();
    }

    public UNARY( ABType t1)  
    {
		membre1 = t1;
    }

    /** Les informations utiles sont transformees en chaine de caractere
     */
    public String toString ()
    {
        return getType()+"("+membre1.toString()+")";
    }

    /** Methode demandant la normalisation du sous arbre.
	Dans le cas des types simples, elle n'a aucun effet
    */
    public ABType normalize ()
    {
		membre1 = membre1.normalize();
		return this;
    }

    /** Va cherche le membre
     */
    public ABType getMembre ()
    {
		return membre1;
    }

    public ABType clone ()
    {
       return new UNARY(membre1.clone());
    }

}   // End of File UNARY.java
