//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : RANGE.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and Restructuring

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class RANGE extends INFIXE

{

    /** Fonction de creation de base
     */
    public RANGE()  
    {
	setType("RANGE");
    }

    public RANGE( ABType t1,ABType t2)  
    {
	super(t1,t2);
	setType("RANGE");
    }

    /** Fonction de Reduction
     */
 
    public ABType reduce (ErrorMessage err)
    {
        return (new LIST(this.membre1,this.membre2)).reduce(err) ;
    } 

} // End Of File RANGE.java
