//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : SET.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Restructuring and Packaging
// May   2007
//       Add Cloning ....

package abtools.TYPING;
              
import  abtools.DEBUGGING.*;
   
public class SET extends UNARY 

{
    /** Fonction de creation de base
     */
    public SET()  
    {
	super();
	setType("SET");
    }

    public SET( ABType t1)  
    {
	super(t1);
	setType("SET");
    }

    /** Fonction de Reduction
     */
 
    public ABType reduce(ErrorMessage err)
    {
        // Le cas echeant on tente la reduction
        ABType tmp1 = (new POW(membre1.clone())).reduce(err);

        return(tmp1); 
    }                 

    public ABType clone ()
    {
       return new SET(membre1.clone());
    }

} // End Of File SET.java
