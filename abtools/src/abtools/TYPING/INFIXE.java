//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : INFIXE.java
// Description    : 
//


// June 2000
//       Creation
// July 2000      v 0.1
//       Add Member operations
// April 2004     v 0.2
//       Packaging and restructuring
// May 2007
//       Add cloning

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class INFIXE extends ABType

{
    ABType member1,member2;

    /** Fonction de creation de base
     */
    public INFIXE()  
    {
		member1 = new ABType();
		member2 = new ABType();
    }

    public INFIXE( ABType t1,ABType t2)  
    {
		member1 = t1;
		member2 = t2;
    }

    public ABType getMember ()
    {
		return member1.clone();
    }


    public ABType getMember2 ()
    {
		return member2.clone();
    }

    public void putMember (ABType t1)
    {
		member1 = t1;
    }

    public void putMember2 (ABType t2)
    {
		member2 = t2;
    }

    /** Les informations utiles sont transformees en chaine de caractere
     */
    public String toString ()
    {
        return getType()+"("+member1.toString()+","+member2.toString()+")";
    }

    /** Methode demandant la normalisation du sous arbre.
	Dans le cas des types simples, elle n'a aucun effet
    */
    public ABType normalize ()
    {
		member1 = member1.normalize();
		member2 = member2.normalize();
		return this;
    }

    public ABType reduce (ErrorMessage err)
    {
		member1 = (member1.clone()).reduce(err);
		member2 = (member2.clone()).reduce(err);
		return this;
    }

    public ABType clone ()
	{
		return new INFIXE (member1.clone(), member2.clone());
	}
	
}   // End of File INFIXE.java
