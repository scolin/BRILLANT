// 
// AUTHOR     : Boulanger Jean-Louis
// EMAIL      : jean.louis.boulanger@wanadoo.fr
// DATE       : February 2002
// FILE       : MyStack.java
//
// DESCRIPTION: A Class for manage a Stack
//              Cette version permet d'integrer la couche debugging que nous avons
//              mis en place dans le cadre d'ABTOOLS
//

// RELEASES
//   February 2002 Creation                     V 0.1
//   April    2004 Packaging and Restructuring  V 0.2
//   July     2004 Stabilized                   V 0.3

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABtools MyStack.
 *
 * @author <a href="mailto:jean.louis.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 * 
 */

package abtools.ANTLR_TOOLS;

// Java Packages
import java.util.Stack;

// Our Packages
import abtools.DEBUGGING.*;


public class MyStack 
{

    /**
     * Debugging object
     **/
    private DEBUG     debugging = null ;
    private Stack     st = null;

    public MyStack ()
    {
	st = new Stack();
    }

    public MyStack (DEBUG debug)
    {
        debugging = debug;
	st        = new Stack();
    }

    public void put (Object oo)
    {
	debugging.println("CLASS Stack, OP put");

	st.push(oo);
    }

    public Object get ()
    {
	debugging.println("CLASS Stack, OP get");

	return st.pop();
    }

    public String toString ()
    {
	debugging.println("CLASS Stack, OP toString");

	return "";
    }
  
} // End of file MyStack.java
