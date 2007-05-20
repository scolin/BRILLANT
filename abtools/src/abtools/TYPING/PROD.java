//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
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
// April 2007
//      Bug correction in REDUCE function
// May 2007
//      Add Cloning

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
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
		Class c1 = member1.getClass();
		Class c2 = member2.getClass();
 
	// la regle de reduction est
	// P(T) * P(R) = P(T*R)

        if (c1.isInstance(new POW()) & c2.isInstance(new POW()) )
        {
		return (new POW( new PROD( member1.getMember(),member2.getMember()) ));
        }
        else
        {
// BJL April 2007
// si T * R avec T et R different ca n'implique pas une ERREUR .. pas de réduction possibl
//		String msg = err.TypeIncompatible(membre1.toString()+"(line"+membre1.getLineNumber()+")",
//		                                  membre2.toString()+"(line"+membre2.getLineNumber()+")");
//        	return (new Typing_ERROR(msg));
		return (this);
        }            
    }


    // BJL August 2001
    public ABType inverse (ErrorMessage err)
    {
		return new PROD(member2.inverse(err), member1.inverse(err));
    }


    public ABType clone ()
    {
       return new PROD(member1.clone(), member2.clone());
    }

    public void typingVerification(ErrorMessage err)
    {
		Class c1 = member1.getClass();
		Class c2 = member2.getClass();


		if (c1.isInstance(new PROD()))
		{
			member1.typingVerification(err);
		}
		else if (c1.isInstance(new ABType()))
		{
			if (!(member1.IsDefined() == true))
            {
				System.out.println(err.IdNotDefined(member1.toString()));
            }
		}

		if (c2.isInstance(new PROD()))
		{
			member2.typingVerification(err);
		}
		else if (c2.isInstance(new ABType()))
		{
			if (!(member2.IsDefined() == true))
				System.out.println(err.IdNotDefined(member2.toString()));
		}
    }

} /* End of Class PROD */
