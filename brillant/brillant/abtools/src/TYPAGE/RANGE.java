//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : RANGE.java
// Description    : 
//


// June 2000
//       Creation

                 
public class RANGE extends INFIXE

{

    /** Fonction de creation de base
     */
    public RANGE()  
    {
	setType("RANGE");
    }

    public RANGE( Type t1,Type t2)  
    {
	super(t1,t2);
	setType("RANGE");
    }

    /** Fonction de Reduction
     */
 
    public Type reduce (ErrorMessage err)
    {
        return (new LIST(this.membre1,this.membre2)).reduce(err) ;
    } 

}
