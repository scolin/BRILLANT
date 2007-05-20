//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : ABType.java
// Description    : This class introduced the basic behaviors for B TYPE.
//

//
// RELASES
// March    2000     v 0.0       Creation
// July     2000     v 0.1       Add Line Number information for error message
// December 2000     v 0.2	 Add the IsDefined function
// August   2001     v 0.3       Add the inverse method
// April    2004     v 0.4       Packaging and restructuring
// May      2007                 Add Cloning
//

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/


package abtools.TYPING;

import abtools.DEBUGGING.*;

public class ABType 
{
    // Line Number for Error message
    private int lineNumber;

    public void setLineNumber (int num)
    {
		lineNumber = num;
    }

    public int getLineNumber ()
    {
		return lineNumber;
    }

    // Activate or Desactivate Debug information 
    public boolean debugging             = false;

    public void Disable_Debugging ()
    {
		debugging = false;
    }
    
    public void Enable_Debugging ()
    {
		debugging = true;
    }
    
    public boolean Debug_Grammar ()
    {
		return debugging;
    }


    // La forme ASCII du type
    private String  textType;

    /** The function for test the type definition
     */
    public boolean IsDefined()
    {
		return  !(textType == "Not Defined");
    }

    /** Fonction de creation de base
     */
    public ABType()  
    {
		textType = "Not Defined";
    }

    public void setType (String tt)
    {
		textType = tt;
    }

    public String getType ()
    {
		return textType;
    }

    /** Possibilite de creer un nouvel ensemble
     */
    public ABType(String new_set)
    {
		textType = new_set;
    }

    /**
     *  Possibilite de creer un nouvel ensemble avec le Numero de ligne
     **/
    public ABType(String new_set, int num)
    {
		textType   = new_set;
		lineNumber = num;
    }

    /** 
     * Les informations utiles sont transformees en chaine de caractere
     **/
    public String toString ()
    {
		return textType;
    }

    public void typingVerification(ErrorMessage err)
    {
		if (this.IsDefined() == false)
           System.out.println(err.IdNotDefined(this.toString()));

    }


    /** 
     * Methode demandant la normalisation du sous arbre.
     * Dans le cas des types simples, elle n'a aucun effet
     **/

    public ABType normalize ()
    {
		return this;
    }


    /** 
     * Fonction de Reduction
     **/

    public ABType reduce (ErrorMessage err)
    {
		return this;
    }

    
    /**
     * Fonction d'inversion
     **/

    public ABType inverse (ErrorMessage err)
    {
		return this;
    }

    public ABType getMember ()
    {
		return this;
    }
	
    public ABType getMember2 ()
    {
		return this;
    }

    public ABType clone()
    {
		return new ABType();
    }

} /* End of class ABType.java */
