//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : BasicWindowsMonitor.java
// DESCRIPTION : 
 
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
 *
 **/

package Interface_Graphique;

// AWT
import java.awt.event.*;
import java.awt.*;

public class BasicWindowsMonitor extends WindowAdapter
{

    public void windowClosing(WindowEvent e) 
    {
	Window w = e.getWindow();

	w.setVisible(false);
	w.dispose();

	System.exit(0);
    }


} // End of file BasicWindowsMonitor.java
