//
// AUTHOR      : Boulanger Jean-Louis
// EMAIL       : jl.boulanger@wanadoo.fr
// FILE        : ParseAction.java
// DESCRIPTION : A simple Action that parse text from a ABToolsEdition object
 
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

// AWT
import java.awt.event.ActionEvent;

// SWING
import javax.swing.*;

public class ParseAction extends AbstractAction
{
    ABToolsEdition editeur;

    public ParseAction (ABToolsEdition ed)
    {
	//	super("", new ImageIcon("icons/paste.gif"));

	editeur = ed;
    }

    public void actionPerformed(ActionEvent e)
    {
	JFrame cFrame = editeur;

	if (cFrame == null)
	{
	    return ;
	}

	((ABToolsEdition) cFrame).parseText();

    }
}
