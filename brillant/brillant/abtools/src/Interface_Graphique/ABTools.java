//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : ABTools.java
// DESCRIPTION : A Swing based user interface to run ABTools
 
// RELEASES:
//
//   February 2001   Creation                              V 0.0
//   April    2001   Add the About Windows                 V 0.1
//                   Add the Properties Class and use it
//                   Add access to the class called Default.
//                

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABTools
 *
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 *
 **/


/**
 * <pre>
 * Synopsis: java ABTools []
 * </pre>
 **/

package Interface_Graphique;

import java.io.*;
import java.util.*;

// AWT
import java.awt.event.*;
import java.awt.*;
import java.beans.*;

// SWING
import javax.swing.*;
import javax.swing.event.*;
import javax.swing.filechooser.*;
import javax.swing.text.*;
import javax.swing.undo.*;
import javax.swing.event.*;



// la classe gérant le LnF Metal
//import javax.swing.plaf.metal.MetalLookAndFeel;


// Personals classe
//import Information.*;

//import Interface_Graphique.swing_tools.*;
import Interface_Graphique.*;
import Interface_Graphique.swing_tools.*;

// Main Class
public class ABTools 
    extends JFrame 
    implements Defaults 
{
    //    public ABTProperties props;

    public static void main( String[] args ) 
    {

// A Mettre a jour en fonction des besoin
// Gestion des arguments ....

	String out        = "AAAA";
        //int    i          = 0;
	//        if ((args.length < 1) || (args.length > 2)) 
	//if (args.length == 0)
	//{
	//}    
	//else if(args[0].equals("text"))
	
	if (args.length > 2)
	{
            Information.usage();
	    System.exit(-1);
        }

	//	out = args[i];


// Fin de mettre a jour

	try 
	{
	    // Creation et lecture des properties de l'application
	    ABTProperties props = new ABTProperties(out);

	    // Verification de la version de JAVA
	    String vers = System.getProperty("java.version");
	    if (vers.compareTo("1.1.2") < 0) 
	    {
		// On a un probleme ce n'est pas la bonne version de JAVA
		System.out.println("WARNING: Swing must be run with a " + "1.1.2 or higher version VM!!!");
		System.exit(-2);
	    }

	    // Creation de l'interface SWING
	    ABTools_View fenetre = new ABTools_View("Another B'Tools");
	}
	catch (Throwable t) 
	{
	    System.out.println("uncaught exception: " + t);
	    t.printStackTrace();
	    System.exit(-1);
	}
    }

} // End of class ABTools
