//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : FUNC_DEF.java
// Description    : 
//


// July 2000
//       Creation

                 
public class FUNC_DEF extends INFIXE
{

    /** Fonction de creation de base
     */
    public FUNC_DEF()  
    {
	super();
	setType("FUNC_DEF");
    }

    public FUNC_DEF( Type t1, Type t2)
    {
        super(t1,t2);
        setType("FUNC_DEF");
    }


    
}
