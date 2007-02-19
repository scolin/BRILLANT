//
// Author          Boulanger Jean-Louis
//                 jean.louis.boulanger@wanadoo.fr
//
// File            AbstractMachine.java
// Description     A particular class which defined an Abstract Machine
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

// Our Packages
import abtools.DEBUGGING.*;

public class AbstractMachine
{
    /** 
     * Debugging object
     **/
    private DEBUG     debugging;


    /**
     * Data structure
     **/
    MyNode        AMnode;
    String        AMname;
    String        AMfile;
    ListAM        AMlistAM;
    MySymbolTable AMsymbolTable;
    ASTterme      AMGOP;

    public AbstractMachine()
    {
	debugging = new DEBUG();
    }

    public AbstractMachine(MyNode node, ListAM lam, MySymbolTable symboltable, String name, String file)
    {
	AMnode        = node;
	AMname        = name;
	AMfile        = file;
	AMlistAM      = lam;
	AMsymbolTable = symboltable;
	debugging     = new DEBUG();
	AMGOP         = null;
    }

    public AbstractMachine(MyNode node, ListAM lam, String name, String file)
    {
	AMnode        = node;
	AMname        = name;
	AMfile        = file;
	AMlistAM      = lam;
	AMsymbolTable = null;
	AMGOP         = null;
	debugging     = new DEBUG();
    }

    public AbstractMachine(MyNode node, ListAM lam, MySymbolTable symboltable, String name, String file, DEBUG debug)
    {
	AMnode        = node;
	AMname        = name;
	AMfile        = file;
	AMlistAM      = lam;
	AMsymbolTable = symboltable;
	debugging     = debug;
	AMGOP         = null;
    }

    public AbstractMachine(MyNode node, ListAM lam, String name, String file, DEBUG debug)
    {
	AMnode        = node;
	AMname        = name;
	AMfile        = file;
	AMlistAM      = lam;
	AMsymbolTable = null;
	AMGOP         = null;
	debugging     = debug;
    }

    public AbstractMachine(MyNode node, ListAM lam, String name, String file, DEBUG debug, ASTterme gop)
    {
	AMnode        = node;
	AMname        = name;
	AMfile        = file;
	AMlistAM      = lam;
	AMsymbolTable = null;
	AMGOP         = gop;
	debugging     = debug;
    }

    public AbstractMachine(MyNode node, ListAM lam, MySymbolTable symboltable, String name, String file, DEBUG debug, ASTterme gop)
    {
	AMnode        = node;
	AMname        = name;
	AMfile        = file;
	AMlistAM      = lam;
	AMsymbolTable = symboltable;
	AMGOP         = gop;
	debugging     = debug;
    }

    public void setDebug (DEBUG newdebug)
    {
	debugging = newdebug;
    }


// Add some DATA

    public void AddPreviousGop(ASTterme gop)
    {
	debugging.println("CLASS AbstractMachine, OP AddPreviousGop");
	AMGOP         = gop;
    }

    public void AddSymbolTable (MySymbolTable symboltable)
    {
	debugging.println("CLASS AbstractMachine, OP AddSymbolTable");
	AMsymbolTable = symboltable;
    }


// Access to internal Data

    public String getName ()
    {
	debugging.println("CLASS AbstractMachine, OP getName");

	return AMname;
    }

    public MyNode getNode ()
    {
	debugging.println("CLASS AbstractMachine, OP getNode");

	return AMnode;
    }

    public String getFile ()
    {
	debugging.println("CLASS AbstractMachine, OP getFile");

	return AMfile;
    }

    public ListAM getLinked ()
    {
	debugging.println("CLASS AbstractMachine, OP getLinked");

	return AMlistAM;
    }

    public MySymbolTable getSymbolTable ()
    {
	debugging.println("CLASS AbstractMachine, OP getSymbolTable");

	return AMsymbolTable;
    }

    public boolean idVerify(String name)
    {
	MyNode tmp = AMsymbolTable.lookupNameInCurrentScope(name);

	return (tmp == null);	
    }

    public String toString() 
    {
	debugging.println("CLASS AbstractMachine, OP toString");

	return "AM Name : "+AMname+"| AM File : "+AMfile+"|";
    }

} // end of class AbstractMachine
