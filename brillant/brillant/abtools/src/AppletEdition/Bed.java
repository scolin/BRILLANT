//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : Bed.java
// DESCRIPTION : An applet for get a text and parse it.
 
// RELEASES:
//
//   May 2001   Creation                              V 0.1
//                

// This file is provided WITHOUT ANY WARRANTY either expressed or implied.
// You may study, use, modify, and distribute it for non-commercial purposes.


/**
 * The ABTools
 *
 * @author <a href="mailto:jl.boulanger@wanadoo.fr">Jean-Louis Boulanger</a>
 * @version 0.1 May 2001
 **/

/**
 * <pre>
 * Synopsis: appletviewer BED.html
 * </pre>
 **/



// APPLET
import java.applet.*;

// AWT
import java.awt.*;

// SWING
import javax.swing.*;

import antlr.*;
import antlr.CharScanner;

public class Bed  extends     JApplet
//        implements ActionListener ,ItemListener 
{

    ABToolsEdition abbed = null;
    //BedControls a1;


    /**
     * Initialize the applet.  Get parameters.
     **/ 

    public void init() 
    {
	// Lecture des properties .....
	// a activer des que possible 

// 	Properties props = new Properties();
// 	try
// 	{
// 	    props.load(getClass().getRessourceAsStream("appletConfig.props");
// 	} 
//         catch (IOException e)
// 	{
// 	    /* echec*/
// 	}

	//setLayout(new GridLayout(1, 1));
	getContentPane().setLayout(new BorderLayout());

	//	getContentPane().add(new JLabel("Ca marche"));

	abbed = new ABToolsEdition(getContentPane());
	


    }


    public void destroy() 
    {
	//	remove(abbed);
    }

    public void start() 
    {
	//	controls.setEnabled(true);

    }

    public void stop() 
    {
	//controls.setEnabled(false);
    }

    public void processEvent(AWTEvent e) 
    {
        if (e.getID() == Event.WINDOW_DESTROY) 
	{
            System.exit(0);
        }
    }

 /**
     * Paint it.
     */
      public void paint(Graphics g) 
     {
 	Frame f  = new Frame("BED");
 	Bed abed = new Bed();

 	abed.init();

 	f.add("Center", abed);
 	f.setSize(300, 300);                   // A verifier
 	f.pack();
	// 	f.show();

 	abed.start();
 
// 	//       Dimension d = getSize();
//         //g.setColor(Color.black);
//         //int xoff = d.width / 3;
//         //int yoff = d.height / 3;
//         //g.drawLine(xoff, 0, xoff, d.height);
//         //g.drawLine(2*xoff, 0, 2*xoff, d.height);
//         //g.drawLine(0, yoff, d.width, yoff);
//         //g.drawLine(0, 2*yoff, d.width, 2*yoff);
 
}                     
    


    public static void main(String args[]) 
    {
	// instanciation de l'applet

	//	Bed abed = new Bed();                      //ca marche aussi ...
	JApplet abed = new Bed();


	// Cree une fenetre dans laquelle doit fonctionner l'applet
	//Frame f  = new Frame("BED");

	final JFrame f = new JFrame("BED");
	f.setSize(300, 300);        

	// place l'applet dans la fenetre
	f.getContentPane().add("Center", abed);

	// pas besoin
// 	f.pack();
// 	f.show();

	// Lance l'applet
	abed.init();
	abed.start();

	// affiche la fenetre visible
	f.setVisible(true);
    }

    /**
     * Applet info.
     **/

    public String getAppletInfo() 
    {
	return "B Editor by Boulanger Jean-Louis (c) 2002";
    }


    /**
     * Parameter info.
     **/

    public String[][] getParameterInfo() 
    {
	String[][] info = {
	                   {"no param","??","??"},
	                  };
	return info;
    }

} // End of file Bed.java
