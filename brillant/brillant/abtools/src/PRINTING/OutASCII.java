//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : OutASCII.java
// Description    : Cette classe permet de définir un aspect graphique pour une 
//                  impression ASCII
//


// June 2000
//       Creation

//
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.  
//

/**
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

                 
public class OutASCII extends OUT
{

    /** 
     *  Differentes fonctions permettant de faire une sortie 
     *	coherente dans un fichier
     **/

    public String Clause ( String txt)
    {
	return ("\n" + txt );
    }

    public String KeyWord ( String txt)
    {
	return (txt);
    }

    public String Separator ( String txt)
    {
        return (" "+txt+ " ");
    }   
}
