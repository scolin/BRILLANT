//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : FUNC_DEF.java
// Description    : 
//


// July  2000
//       Creation
// April 2004
//       Restructuring and Packaging

package abtools.TYPING;

import  abtools.DEBUGGING.*;

public class FUNC_DEF extends INFIXE
{

    /** Fonction de creation de base
     */
    public FUNC_DEF()  
    {
	super();
	setType("FUNC_DEF");
    }

    public FUNC_DEF( ABType t1, ABType t2)
    {
        super(t1,t2);
        setType("FUNC_DEF");
    }


    
} // End of file FUNC_DEF.java
