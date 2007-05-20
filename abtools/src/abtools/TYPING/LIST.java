//
// Author         : Boulanger Jean-Louis
// Email          : jean.louis.boulanger@wanadoo.fr
//
// File           : LIST.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and restructuring
// May 2007
//       add cloning

package abtools.TYPING;

import  abtools.DEBUGGING.*;
                 
public class LIST extends INFIXE 

{
    ABType joker = new JOKER();	// On cree une fois pour toute le joker car il est souvent utilise.

    /** Fonction de creation de base
     */
    public LIST()  
    {
		setType(",");
    }

    public LIST(ABType t1,ABType t2)  
    {
		super(t1,t2);
		setType(",");
    }

    /** Fonction de Reduction
     */

    public ABType reduce(ErrorMessage err)
    {
	// Le cas echeant on tente la reduction
		ABType tmp1 = (member1.clone()).reduce(err);
		ABType tmp2 = (member2.clone()).reduce(err);

	// Le compare fonctionne mieux que le simple == entre deux chaines
	// surprenant mais c'est comme ca

	// Plusieurs cas, car il y a la notion de joker, qui est un type compatible avec
	// tous les autres.

		if      ( tmp1.toString().compareTo(joker.toString())==0 )
			return(member2);
		else if ( tmp2.toString().compareTo(joker.toString())==0 ) 
			return(member1);
		else if ( tmp1.toString().compareTo(tmp2.toString() )==0 )
			return(member2);
		else
		{
			String msg = err.TypeIncompatible(tmp1.toString(), member2.toString());
			return (new Typing_ERROR(msg));
		}
	}

	
} // End Of File LIST.java
