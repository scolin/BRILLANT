//
// Author          Boulanger Jean-Louis
//                 jean.louis.boulanger@wanadoo.fr
//
// File            ASTterme.java
// Description     A particular class which destructure the basic AST
//


 
// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.



/**
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 **/


 
// July 2001      v 0.1
//       Creation
// April 2004     v 0.2
//       Packaging and Restructuring
// July  2004     v 0.3
//       Stabilized

package abtools.ANTLR_TOOLS;

// Java Packages
import java.util.Hashtable;
import java.util.Enumeration;

//Our Package
import abtools.DEBUGGING.*;

public class ASTterme
{
    /** 
     * Debugging object
     **/
    private DEBUG     debugging;


    /**
     * Data structure
     **/
    MyNode        Cnode=null;           // C
    MyNode        Pnode=null;           // P
    MyNode        Inode=null;           // I

    MyNode        INITnode = null;

    /** 
     * table where all defined operation are mapped
     **/
    private Hashtable   ListOP;
    private int         MAX_PROJECTABLE = 533;
    private Enumeration ke;                   // ke nd ve are link to the hashtable, it permit hashtable walking
    private Enumeration ve;




    public ASTterme()
    {
	ListOP    = new Hashtable(MAX_PROJECTABLE);
	debugging = new DEBUG();
    }

    public ASTterme(DEBUG debug)
    {
	ListOP    = new Hashtable(MAX_PROJECTABLE);
	debugging = debug;
    }

// Access to internal Data
    public void putC (MyNode node )
    {
	debugging.println("CLASS ASTterme, OP putC");
	Cnode        = node;
    }

    public MyNode getC ()
    {
	debugging.println("CLASS ASTterme, OP getC");
	return Cnode;
    }

    public void putP (MyNode node )
    {
	debugging.println("CLASS ASTterme, OP putP");
	Pnode        = node;
    }

    public MyNode getP ()
    {
	debugging.println("CLASS ASTterme, OP getP");
	return Pnode;
    }

    public void putI (MyNode node )
    {
	debugging.println("CLASS ASTterme, OP putI");
	Inode        = node;
    }

    public MyNode getI ()
    {
	debugging.println("CLASS ASTterme, OP getI");
	return Inode;
    }

    public void putINIT (MyNode node )
    {
	debugging.println("CLASS ASTterme, OP putINIT");
	INITnode        = node;
    }

    public MyNode getINIT ()
    {
	debugging.println("CLASS ASTterme, OP getINIT");
	return INITnode;
    }

    public void putAnOp (MyNode node )
    {
	debugging.println("CLASS ASTterme, OP putAnOp");
	ListOP.put(node.getText(),node);
    }

    public void initGetOP ()
    {
	debugging.println("CLASS ASTterme, OP initGetOP");

	ke = ListOP.keys();
	ve = ListOP.elements();
    }

    public boolean listOpIsNotEmpty ()
    {
	debugging.println("CLASS ASTterme, OP listOpIsNotEmpty");
	return ke.hasMoreElements();
    }

    public MyNode getAnOp ()
    {
	debugging.println("CLASS ASTterme, OP getAnOp");
	// Consommation d'un element
	String tmp = ke.nextElement().toString();

	return (MyNode) ve.nextElement();
    }
 

    public String toString() 
    {
	debugging.println("CLASS ASTterme, OP toString");

	return "CLASS ASTterme, OP toString is Not Implemented";
    }

} // end of class ASTterme
