//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : RANGE.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and Restructuring
// May 2007
//       Add cloning 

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
        return (new LIST(this.member1,this.member2)).reduce(err) ;
    } 

    public ABType clone ()
    {
       return new RANGE( member1.clone(), member2.clone());
    }

} // End Of File RANGE.java
