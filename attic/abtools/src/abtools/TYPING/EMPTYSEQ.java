//
// Author         : Boulanger Jean-Louis
// Email          : jl.boulanger@wanadoo.fr
//
// File           : EMPTYSEQ.java
// Description    : 
//


// June 2000
//       Creation
// April 2004
//       Packaging and restructuring

package abtools.TYPING;

import abtools.DEBUGGING.*;
                 
public class EMPTYSEQ extends ABType
{
    /** Fonction de creation de base
     */
    public EMPTYSEQ()  
    {
	setType("EMPTYSEQ");
    }


   /** Methode demandant la normalisation du sous arbre.
        Dans le cas des types simples, elle n'a aucun effet
    */

    // Le type de [] est P(T*Z) avec T et Z qcq
    // dans notre cas on met T=Z={}

    public ABType normalize ()
    {
	/** Le type de [] est P(T*Z) avec T et Z qcq
	    dans notre cas on met T=Z={}
	*/

	ABType empty = new EMPTYSET();

        return new POW ( new PROD(empty,empty) );
    }



}
