//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : CONSTANT.java
// Description    : 
//


// July  2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class CONSTANT extends UNARY 

{


    /** Fonction de creation de base
     */
    public CONSTANT()  
    {
	super();
	setType("CONSTANT");
    }

    public CONSTANT( ABType t1)  
    {
	super(t1);
	setType("CONSTANT");
    }

    public ABType clone ()
    {
       return new CONSTANT(membre1.clone());
    }

}   // End of File CONSTANT.java
