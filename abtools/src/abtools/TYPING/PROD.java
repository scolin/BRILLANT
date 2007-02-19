//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : PROD.java
// Description    : 
//


// June 2000
//     	Creation
// December 2001
//	Modify the reduce operation	
// April 2004
//      Packaging and restructuring

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.TYPING;

import  abtools.DEBUGGING.*;

public class PROD extends INFIXE 
{

    /** 
     * Fonction de creation de base
     **/

    public PROD()  
    {
	setType("PROD");
    }

    public PROD( ABType t1,ABType t2)  
    {
	super(t1,t2);
	setType("PROD");
    }


    public ABType reduce(ErrorMessage err)
    {
	//BJL December 2001
	Class c1 = membre1.getClass();
	Class c2 = membre2.getClass();
 
	// la regle de reduction est
	// P(T) * P(R) = P(T*R)

        if (c1.isInstance(new POW()) & c2.isInstance(new POW()) )
        {
		return (new POW( new PROD( membre1.getMembre(),membre2.getMembre()) ));
        }
        else
        {
        	String msg = err.TypeIncompatible(membre1.toString()+"(line"+membre1.getLineNumber()+")",
        	                                  membre2.toString()+"(line"+membre2.getLineNumber()+")");
        	return (new Typing_ERROR(msg));
        }            
    }


    // BJL August 2001
    public ABType inverse (ErrorMessage err)
    {
	return new PROD(membre2.inverse(err), membre1.inverse(err));
    }


    public void typingVerification(ErrorMessage err)
    {
	Class c1 = membre1.getClass();
	Class c2 = membre2.getClass();


	if (c1.isInstance(new PROD()))
	{
	    membre1.typingVerification(err);
	}
	else if (c1.isInstance(new ABType()))
	{
	    if (!(membre1.IsDefined() == true))
            {
		System.out.println(err.IdNotDefined(membre1.toString()));
            }
	}

	if (c2.isInstance(new PROD()))
	{
	    membre2.typingVerification(err);
	}
	else if (c2.isInstance(new ABType()))
	{
	    if (!(membre2.IsDefined() == true))
		System.out.println(err.IdNotDefined(membre2.toString()));
	}
    }

} /* End of Class PROD */
