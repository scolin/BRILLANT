//
// Author          Boulanger Jean-Louis
//                 jean.louis.boulanger@wanadoo.fr
//
// File            Project.java
// Description     A particular class which defined My project management
//
 
 
// April 2001      v 0.1
//       Creation
// April 2004      v 0.2
//       Add Package Structuration
// July  2004      v 0.3
//       Stabilized
 
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.

/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/

package abtools.ANTLR_TOOLS;

// JAVA Package
import java.util.Hashtable;
import java.util.Enumeration;

// Our Packages
import abtools.DEBUGGING.*;
//import AbstractMachine;

public class Project
{

    /** 
     * table where all defined abstract machine are mapped to B code
     **/
    private Hashtable projectTable;
    private int       MAX_PROJECTABLE = 533;

    /** 
     * Debugging object
     **/
    private DEBUG     debugging;


    public Project()
    {
	projectTable = new Hashtable(MAX_PROJECTABLE);
	debugging    = new DEBUG();
    }

    public Project ( DEBUG debug)
    {
	projectTable = new Hashtable(MAX_PROJECTABLE);
	debugging    = debug;
    }




    public AbstractMachine Add_AM ( AbstractMachine AM )
    {
	debugging.println("CLASS Project, OP add, PARAMETER name = " + AM.getName());

	return (AbstractMachine) projectTable.put(AM.getName(),AM);
    }



    /**
     * lookup a fully scoped name in the symbol table 
     **/
    public AbstractMachine lookupName(String name) 
    {
      	debugging.println("CLASS Project, OP lookupName, PARAMETER name = " + name);

	return (AbstractMachine) projectTable.get(name);
    }

    public String toString() 
    {
	debugging.println("CLASS Project, OP toString");

	StringBuffer buff = new StringBuffer(300);

	Enumeration ke = projectTable.keys();
	Enumeration ve = projectTable.elements();
    
	while(ke.hasMoreElements()) 
	{
	    buff.append(    "key      "+ke.nextElement().toString() 
			  + " Element "+((AbstractMachine)ve.nextElement()).toString()
			  + "\n"
		       );
	}

	buff.append("\n");

	return buff.toString();
    }


} // end of class Project 
