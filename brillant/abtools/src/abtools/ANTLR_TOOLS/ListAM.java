//
// Author          Boulanger Jean-Louis
//                 jean.louis.boulanger@wanadoo.fr
//
// File            ListAM.java
// Description     
//
 
 
// April 2001      v 0.1
//       Creation
// April 2004      v 0.2
//       Packaging and Restructuring
// July  2004      v 0.3
//       Stabilized 

 
 
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.ANTLR_TOOLS;

import java.util.Hashtable;
import java.util.Enumeration;

import abtools.DEBUGGING.*;

public class ListAM
{

    /** 
     * table where all defined abstract machine are mapped to B code
     **/
    private Hashtable Table;
    private int       MAX_PROJECTABLE = 533;

    /** 
     * Debugging object
     **/
    private DEBUG     debugging;

    private Enumeration ke;
    private Enumeration ve;

    public ListAM()
    {
	Table = new Hashtable(MAX_PROJECTABLE);
	debugging    = new DEBUG();
    }

    public ListAM ( DEBUG debug)
    {
	Table = new Hashtable(MAX_PROJECTABLE);
	debugging    = debug;
    }




    public LinkedAM Add_AM ( LinkedAM AM )
    {
	debugging.println("CLASS Project, OP add, PARAMETER name = " + AM.getName());

	return (LinkedAM) Table.put(AM.getName(),AM);
    }



    /**
     * lookup a fully scoped name in the symbol table 
     **/
    public LinkedAM lookupName(String name) 
    {
      	debugging.println("CLASS Project, OP lookupName, PARAMETER name = " + name);

	return (LinkedAM) Table.get(name);
    }

    public String toString() 
    {
	debugging.println("CLASS ListAM, OP toString");

	StringBuffer buff = new StringBuffer(300);

	Enumeration ke = Table.keys();
	Enumeration ve = Table.elements();
    
	while(ke.hasMoreElements()) 
	{
	    buff.append(        "key      "+ ke.nextElement().toString() 
			      + " Element "+ ((LinkedAM) ve.nextElement()).toString()
			      + "\n"
		       );
	}

	buff.append("\n");

	return buff.toString();
    }

    public void init ()
    {
	ke = Table.keys();
	ve = Table.elements();
    }

    public boolean isNotEmpty ()
    {
	return ke.hasMoreElements();
    }

    public LinkedAM getAM ()
    {
	if (this.isNotEmpty())
	{
	    // Consommation d'un element
	    String tmp = ke.nextElement().toString();

	    return (LinkedAM) ve.nextElement();
	}
	else
	    return null;
    }


} // end of class ListAM 
