//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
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

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class INFIXE extends Type

{
    Type membre1,membre2;

    /** Fonction de creation de base
     */
    public INFIXE()  
    {
	membre1 = new Type();
	membre2 = new Type();
    }

    public INFIXE( Type t1,Type t2)  
    {
	membre1 = t1;
	membre2 = t2;
    }

    public Type getMember1 ()
    {
	return membre1;
    }


    public Type getMember2 ()
    {
	return membre2;
    }

    public void putMember1 (Type t1)
    {
	membre1 = t1;
    }


    public void putMember2 (Type t2)
    {
	membre2 = t2;
    }

    /** Les informations utiles sont transformees en chaine de caractere
     */
    public String toString ()
    {
        return getType()+"("+membre1.toString()+","+membre2.toString()+")";
    }

    /** Methode demandant la normalisation du sous arbre.
	Dans le cas des types simples, elle n'a aucun effet
    */
    public Type normalize ()
    {

	membre1 = membre1.normalize();
	membre2 = membre2.normalize();
	return this;
    }

    public Type reduce (ErrorMessage err)
    {

	membre1 = membre1.reduce(err);
	membre2 = membre2.reduce(err);
	return this;
    }

}   // End of File INFIXE.java
